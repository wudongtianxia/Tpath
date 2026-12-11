#include "tpath.hpp"

#include <algorithm>
#include <fstream>
#include <limits>
#include <numeric>
#include <queue>
#include <sstream>
#include <stdexcept>
#include <tuple>
#include <utility>

namespace tpath {
namespace {

using Wide = __int128_t;

struct Window { std::size_t begin = 0, end = 0; };
struct Bound {
    bool set = false;
    Time low = 0, high = 0;
    void add(Time first, Time last) {
        if (!set) { low = first; high = last; set = true; }
        else { low = std::min(low, first); high = std::max(high, last); }
    }
};

class Engine {
    const Graph& graph;
    const Query& query;
    const std::function<void(const Path&)>& emit;
    std::size_t source = 0, target = 0, k = 0;
    std::uint64_t count = 0;
    std::vector<Window> windows;
    std::vector<std::size_t> candidates;
    bool indexed = false;
    std::vector<std::size_t> out_offsets, in_offsets, out_edges, in_edges;
    std::vector<std::size_t> dfs_offsets, dfs_edges;
    std::vector<int> dfs_distances;
    std::vector<std::int64_t> distance;
    std::vector<std::size_t> filter_degree;
    std::vector<Bound> filter_bounds;
    std::vector<std::uint8_t> filter_visited, filter_candidate, filter_queued;

    bool active(std::size_t e) const { return windows[e].begin < windows[e].end; }

    std::size_t locate(std::size_t e, Wide value, bool upper) const {
        const auto& times = graph.edges[e].times;
        auto low = windows[e].begin, high = windows[e].end;
        while (low < high) {
            const auto middle = low + (high - low) / 2;
            if (Wide(times[middle]) < value || (upper && Wide(times[middle]) == value))
                low = middle + 1;
            else high = middle;
        }
        return low;
    }

    void trim(std::size_t e, Wide low, bool strict_low, Wide high, bool strict_high) {
        if (!active(e)) return;
        const auto& times = graph.edges[e].times;
        if ((strict_low ? Wide(times[windows[e].begin]) > low
                        : Wide(times[windows[e].begin]) >= low) &&
            (strict_high ? Wide(times[windows[e].end - 1]) < high
                         : Wide(times[windows[e].end - 1]) <= high)) return;
        const auto begin = locate(e, low, strict_low);
        const auto end = locate(e, high, !strict_high);
        windows[e] = {std::min(begin, end), end};
    }

    void bfs(std::size_t root, bool reverse, std::vector<std::int64_t>& d,
             std::vector<std::size_t>& reached, bool full, std::size_t limit) {
        d.assign(graph.vertices.size(), -1);
        reached.clear();
        d[root] = 0;
        reached.push_back(root);
        for (std::size_t head = 0; head < reached.size(); ++head) {
            const auto u = reached[head];
            if (std::size_t(d[u]) >= limit) continue;
            const auto first = reverse ? (full || !indexed ? graph.in_offsets[u] : in_offsets[u])
                                       : (full || !indexed ? graph.out_offsets[u] : out_offsets[u]);
            const auto last = reverse ? (full || !indexed ? graph.in_offsets[u+1] : in_offsets[u+1])
                                      : (full || !indexed ? graph.out_offsets[u+1] : out_offsets[u+1]);
            for (auto i = first; i < last; ++i) {
                const auto e = reverse ? (full || !indexed ? graph.in_edges[i] : in_edges[i])
                                       : (full || !indexed ? i : out_edges[i]);
                const auto& edge = graph.edges[e];
                if (edge.from == edge.to || edge.to == source || edge.from == target) continue;
                if (!full && !indexed && !active(e)) continue;
                const auto v = reverse ? edge.from : edge.to;
                if (d[v] < 0) { d[v] = d[u] + 1; reached.push_back(v); }
            }
        }
    }

    void select_candidates() {
        const auto half = k / 2;
        std::vector<std::int64_t> forward, backward;
        std::vector<std::size_t> reached_forward, reached_backward;
        bfs(source, false, forward, reached_forward, true, half);
        bfs(target, true, backward, reached_backward, true, k - half);

        auto collect = [&](std::size_t e) {
            const auto& edge = graph.edges[e];
            if (edge.from == edge.to || edge.to == source || edge.from == target || active(e)) return;
            windows[e] = {0, edge.times.size()};
            candidates.push_back(e);
        };
        for (auto u : reached_forward) if (std::size_t(forward[u]) < half)
            for (auto i = graph.out_offsets[u]; i < graph.out_offsets[u+1]; ++i) collect(i);
        for (auto u : reached_backward) if (std::size_t(backward[u]) < k - half)
            for (auto i = graph.in_offsets[u]; i < graph.in_offsets[u+1]; ++i)
                collect(graph.in_edges[i]);

        if (candidates.empty()) { distance = std::move(backward); return; }
        indexed = k <= 6;
        if (indexed) {
            out_offsets.assign(graph.vertices.size() + 1, 0);
            in_offsets.assign(graph.vertices.size() + 1, 0);
            for (auto e : candidates) {
                ++out_offsets[graph.edges[e].from + 1];
                ++in_offsets[graph.edges[e].to + 1];
            }
            std::partial_sum(out_offsets.begin(), out_offsets.end(), out_offsets.begin());
            std::partial_sum(in_offsets.begin(), in_offsets.end(), in_offsets.begin());
            out_edges.resize(candidates.size());
            in_edges.resize(candidates.size());
            auto out_cursor = out_offsets, in_cursor = in_offsets;
            for (auto e : candidates) {
                out_edges[out_cursor[graph.edges[e].from]++] = e;
                in_edges[in_cursor[graph.edges[e].to]++] = e;
            }
        }

        bfs(source, false, forward, reached_forward, false, k);
        bfs(target, true, backward, reached_backward, false, k);
        std::vector<std::uint8_t> keep(graph.vertices.size(), 0);
        for (auto u : reached_forward)
            keep[u] = backward[u] >= 0 && std::size_t(forward[u]) + std::size_t(backward[u]) <= k;
        for (auto e : candidates) {
            const auto& edge = graph.edges[e];
            if (!keep[edge.from] || !keep[edge.to]) windows[e] = {};
        }
        distance = std::move(backward);
    }

    void filter(bool reverse) {
        const auto root = reverse ? target : source;
        const auto finish = reverse ? source : target;
        auto out_begin = [&](std::size_t u) { return indexed ? out_offsets[u] : graph.out_offsets[u]; };
        auto in_begin = [&](std::size_t u) { return indexed ? in_offsets[u] : graph.in_offsets[u]; };
        auto out_edge = [&](std::size_t i) { return indexed ? out_edges[i] : i; };
        auto in_edge = [&](std::size_t i) { return indexed ? in_edges[i] : graph.in_edges[i]; };
        Bound endpoint;
        const auto start = reverse ? in_begin(root) : out_begin(root);
        const auto stop = reverse ? in_begin(root+1) : out_begin(root+1);
        for (auto i = start; i < stop; ++i) {
            const auto e = reverse ? in_edge(i) : out_edge(i);
            if (active(e)) endpoint.add(graph.edges[e].times[windows[e].begin],
                                        graph.edges[e].times[windows[e].end - 1]);
        }
        auto clear = [&] { for (auto e : candidates) windows[e] = {}; };
        if (!endpoint.set) { clear(); return; }
        const Wide global_low = reverse ? Wide(endpoint.low) - query.max_span
                                        : Wide(std::numeric_limits<Time>::min());
        const Wide global_high = reverse ? Wide(std::numeric_limits<Time>::max())
                                         : Wide(endpoint.high) + query.max_span;

        if (filter_degree.empty()) {
            filter_degree.resize(graph.vertices.size());
            filter_bounds.resize(graph.vertices.size());
            filter_visited.resize(graph.vertices.size());
            filter_candidate.resize(graph.vertices.size());
            filter_queued.resize(graph.vertices.size());
        }
        auto& degree = filter_degree;
        auto& bounds = filter_bounds;
        auto& visited = filter_visited;
        auto& candidate_vertex = filter_candidate;
        auto& queued = filter_queued;
        std::vector<std::size_t> participating;
        for (auto e : candidates) {
            if (!active(e)) continue;
            for (auto u : {graph.edges[e].from, graph.edges[e].to}) if (!candidate_vertex[u]) {
                candidate_vertex[u] = 1;
                participating.push_back(u);
            }
            ++degree[reverse ? graph.edges[e].from : graph.edges[e].to];
        }
        auto reset = [&] {
            for (auto u : participating) {
                degree[u] = 0;
                bounds[u] = {};
                visited[u] = candidate_vertex[u] = queued[u] = 0;
            }
        };
        bounds[root] = endpoint;
        auto prune = [&](std::size_t u, std::size_t e) {
            if (u != root && !bounds[u].set) { windows[e] = {}; return; }
            Wide low = global_low, high = global_high;
            bool strict_low = false, strict_high = false;
            if (u != root) {
                if (reverse) {
                    low = std::max(low, Wide(bounds[u].low) - query.max_span);
                    high = bounds[u].high;
                    strict_high = true;
                } else {
                    low = bounds[u].low;
                    strict_low = true;
                    high = std::min(high, Wide(bounds[u].high) + query.max_span);
                }
            }
            trim(e, low, strict_low, high, strict_high);
        };

        std::queue<std::size_t> todo;
        todo.push(root);
        if (reverse) for (auto u : participating)
            if (u != root && degree[u] == 0) todo.push(u);
        while (!todo.empty()) {
            const auto u = todo.front(); todo.pop();
            if (visited[u]) continue;
            visited[u] = 1;
            const auto begin = reverse ? in_begin(u) : out_begin(u);
            const auto end = reverse ? in_begin(u+1) : out_begin(u+1);
            for (auto i = begin; i < end; ++i) {
                const auto e = reverse ? in_edge(i) : out_edge(i);
                if (!active(e)) continue;
                const auto v = reverse ? graph.edges[e].from : graph.edges[e].to;
                prune(u, e);
                if (active(e)) bounds[v].add(graph.edges[e].times[windows[e].begin],
                                             graph.edges[e].times[windows[e].end - 1]);
                if (--degree[v] == 0) todo.push(v);
            }
        }

        // Propagate updated bounds through the current temporal windows.
        for (auto u : participating) if (bounds[u].set) { todo.push(u); queued[u] = 1; }
        if (todo.empty()) { clear(); reset(); return; }
        while (!todo.empty()) {
            const auto u = todo.front(); todo.pop();
            visited[u] = 1;
            auto begin = reverse ? out_begin(u) : in_begin(u);
            auto end = reverse ? out_begin(u+1) : in_begin(u+1);
            for (auto i = begin; i < end; ++i) {
                const auto e = reverse ? out_edge(i) : in_edge(i);
                if (!active(e)) continue;
                const auto first = reverse ? locate(e, global_low, false) : windows[e].begin;
                const auto last = reverse ? windows[e].end : locate(e, global_high, true);
                if (first < last) bounds[u].add(graph.edges[e].times[first], graph.edges[e].times[last - 1]);
            }
            begin = reverse ? in_begin(u) : out_begin(u);
            end = reverse ? in_begin(u+1) : out_begin(u+1);
            for (auto i = begin; i < end; ++i) {
                const auto e = reverse ? in_edge(i) : out_edge(i);
                if (!active(e)) continue;
                const auto v = reverse ? graph.edges[e].from : graph.edges[e].to;
                prune(u, e);
                if (!visited[v] && !queued[v]) { queued[v] = 1; todo.push(v); }
            }
        }
        if (!visited[finish]) clear();
        reset();
    }

    void build_dfs_index() {
        dfs_offsets.assign(graph.vertices.size() + 1, 0);
        for (auto e : candidates)
            if (active(e) && distance[graph.edges[e].to] >= 0)
                ++dfs_offsets[graph.edges[e].from + 1];
        std::partial_sum(dfs_offsets.begin(), dfs_offsets.end(), dfs_offsets.begin());
        dfs_edges.resize(dfs_offsets.back());
        auto cursor = dfs_offsets;
        for (auto e : candidates)
            if (active(e) && distance[graph.edges[e].to] >= 0)
                dfs_edges[cursor[graph.edges[e].from]++] = e;
        dfs_distances.resize(dfs_edges.size());
        for (std::size_t u = 0; u < graph.vertices.size(); ++u) {
            const auto begin = dfs_offsets[u], end = dfs_offsets[u+1];
            std::sort(dfs_edges.begin() + begin, dfs_edges.begin() + end,
                      [&](std::size_t a, std::size_t b) {
                const auto da = distance[graph.edges[a].to], db = distance[graph.edges[b].to];
                return da < db || (da == db && a < b);
            });
            for (auto i = begin; i < end; ++i)
                dfs_distances[i] = static_cast<int>(distance[graph.edges[dfs_edges[i]].to]);
        }
    }

    std::size_t frame_end(std::size_t u, std::size_t depth) const {
        const auto begin = dfs_offsets[u], end = dfs_offsets[u+1];
        const auto limit = static_cast<int>(k - depth - 1);
        return static_cast<std::size_t>(std::upper_bound(dfs_distances.begin() + begin,
                                                         dfs_distances.begin() + end, limit)
                                        - dfs_distances.begin());
    }

    void found(const Path& path) {
        if (count == std::numeric_limits<std::uint64_t>::max())
            throw std::overflow_error("temporal path count overflow");
        ++count;
        if (emit) emit(path);
    }

    void vertex_first() {
        struct Frame { std::size_t vertex, next, end, incoming; };
        const auto no_edge = std::numeric_limits<std::size_t>::max();
        std::vector<Frame> stack{{source, dfs_offsets[source], frame_end(source, 0), no_edge}};
        std::vector<std::size_t> edge_path;
        std::vector<std::uint8_t> visited(graph.vertices.size(), 0);
        visited[source] = 1;
        Path path;
        if (emit) path.vertices.push_back(graph.vertices[source]);

        auto enumerate_times = [&](auto&& self, std::size_t depth, Time first, Time previous) -> void {
            if (depth == edge_path.size()) { found(path); return; }
            const auto e = edge_path[depth];
            const auto& times = graph.edges[e].times;
            auto index = depth ? locate(e, previous, true) : windows[e].begin;
            for (; index < windows[e].end; ++index) {
                const auto time = times[index];
                if (depth && Wide(time) - first > query.max_span) break;
                if (emit) path.times.push_back(time);
                self(self, depth + 1, depth ? first : time, time);
                if (emit) path.times.pop_back();
            }
        };
        auto possible_after = [&](std::size_t e) {
            if (edge_path.empty()) return true;
            const auto& current = graph.edges[e].times;
            const auto last = edge_path.back(), first = edge_path.front();
            return current[windows[e].end - 1] > graph.edges[last].times[windows[last].begin] &&
                   Wide(current[windows[e].begin]) <=
                       Wide(graph.edges[first].times[windows[first].end - 1]) + query.max_span;
        };

        while (!stack.empty()) {
            auto& frame = stack.back();
            if (edge_path.size() >= k || frame.next == frame.end) {
                visited[frame.vertex] = 0;
                const auto incoming = frame.incoming;
                stack.pop_back();
                if (incoming != no_edge) {
                    edge_path.pop_back();
                    if (emit) path.vertices.pop_back();
                }
                continue;
            }
            const auto e = dfs_edges[frame.next++];
            const auto& edge = graph.edges[e];
            if (visited[edge.to] || edge_path.size() + 1 + std::size_t(distance[edge.to]) > k ||
                !possible_after(e)) continue;
            edge_path.push_back(e);
            if (emit) path.vertices.push_back(graph.vertices[edge.to]);
            if (edge.to == target) {
                enumerate_times(enumerate_times, 0, 0, 0);
                if (emit) path.vertices.pop_back();
                edge_path.pop_back();
            } else if (edge_path.size() + 1 == k) {
                // Only a direct edge to the target can complete this skeleton.
                const auto end = frame_end(edge.to, edge_path.size());
                for (auto i = dfs_offsets[edge.to]; i < end; ++i) {
                    const auto last = dfs_edges[i];
                    if (graph.edges[last].to != target || !possible_after(last)) continue;
                    edge_path.push_back(last);
                    if (emit) path.vertices.push_back(graph.vertices[target]);
                    enumerate_times(enumerate_times, 0, 0, 0);
                    if (emit) path.vertices.pop_back();
                    edge_path.pop_back();
                }
                if (emit) path.vertices.pop_back();
                edge_path.pop_back();
            } else {
                visited[edge.to] = 1;
                stack.push_back({edge.to, dfs_offsets[edge.to], frame_end(edge.to, edge_path.size()), e});
            }
        }
    }

    void timestamp_first() {
        struct Frame { std::size_t vertex, next, end, timestamp; };
        std::vector<Frame> stack{{source, dfs_offsets[source], frame_end(source, 0), 0}};
        std::vector<std::uint8_t> visited(graph.vertices.size(), 0);
        visited[source] = 1;
        Path path;
        if (emit) path.vertices.push_back(graph.vertices[source]);
        auto pop = [&] {
            visited[stack.back().vertex] = 0;
            stack.pop_back();
            if (emit) path.vertices.pop_back();
            if (!path.times.empty()) path.times.pop_back();
        };
        while (!stack.empty()) {
            auto& frame = stack.back();
            if (path.times.size() >= k || frame.next == frame.end) { pop(); continue; }
            const auto e = dfs_edges[frame.next];
            const auto& edge = graph.edges[e];
            if (visited[edge.to] ||
                path.times.size() + 1 + std::size_t(distance[edge.to]) > k) {
                ++frame.next; frame.timestamp = 0; continue;
            }
            if (!path.times.empty() &&
                (edge.times[windows[e].end - 1] <= path.times.back() ||
                 Wide(edge.times[windows[e].begin]) - path.times.front() > query.max_span)) {
                ++frame.next; frame.timestamp = 0; continue;
            }
            auto index = std::max(frame.timestamp, windows[e].begin);
            if (frame.timestamp == 0 && !path.times.empty() && edge.times[index] <= path.times.back())
                index = locate(e, path.times.back(), true);
            if (index >= windows[e].end ||
                (!path.times.empty() && Wide(edge.times[index]) - path.times.front() > query.max_span)) {
                ++frame.next; frame.timestamp = 0; continue;
            }
            frame.timestamp = index + 1;
            if (edge.to == target) {
                const Wide max_time = path.times.empty() ? Wide(std::numeric_limits<Time>::max())
                    : Wide(path.times.front()) + query.max_span;
                if (emit) path.vertices.push_back(graph.vertices[target]);
                for (; index < windows[e].end && Wide(edge.times[index]) <= max_time; ++index) {
                    if (emit) path.times.push_back(edge.times[index]);
                    found(path);
                    if (emit) path.times.pop_back();
                }
                if (emit) path.vertices.pop_back();
                ++frame.next; frame.timestamp = 0;
                continue;
            }
            visited[edge.to] = 1;
            if (emit) path.vertices.push_back(graph.vertices[edge.to]);
            path.times.push_back(edge.times[index]);
            stack.push_back({edge.to, dfs_offsets[edge.to], frame_end(edge.to, path.times.size()), 0});
        }
    }

public:
    Engine(const Graph& graph, const Query& query, const std::function<void(const Path&)>& emit)
        : graph(graph), query(query), emit(emit), windows(graph.edges.size()) {}

    std::uint64_t run() {
        if (query.max_span < 0) throw std::invalid_argument("span must be nonnegative");
        auto lookup = [&](Vertex id) {
            if (graph.direct_ids)
                return id >= 0 && std::uint64_t(id) < graph.vertices.size()
                    ? std::size_t(id) : graph.vertices.size();
            auto it = graph.ids.find(id);
            return it == graph.ids.end() ? graph.vertices.size() : it->second;
        };
        source = lookup(query.source);
        target = lookup(query.target);
        if (source == graph.vertices.size() || target == graph.vertices.size() ||
            source == target || query.max_hops == 0) return 0;
        k = std::min(query.max_hops, graph.vertices.size() - 1);
        select_candidates();
        filter(false);
        filter(true);
        if (distance[source] < 0) return 0;
        build_dfs_index();
        if (k <= 6) vertex_first();
        else timestamp_first();
        return count;
    }
};

} // namespace

Graph::Graph(std::vector<InputEdge> input) {
    Vertex min_id = std::numeric_limits<Vertex>::max(), max_id = -1;
    for (const auto& edge : input) {
        min_id = std::min({min_id, edge.from, edge.to});
        max_id = std::max({max_id, edge.from, edge.to});
    }
    direct_ids = !input.empty() && min_id >= 0 && max_id <= 100000000;
    if (direct_ids) {
        vertices.resize(std::size_t(max_id) + 1);
        std::iota(vertices.begin(), vertices.end(), Vertex{0});
    } else {
        vertices.reserve(input.size() * 2);
        for (const auto& edge : input) {
            vertices.push_back(edge.from);
            vertices.push_back(edge.to);
        }
        std::sort(vertices.begin(), vertices.end());
        vertices.erase(std::unique(vertices.begin(), vertices.end()), vertices.end());
        for (std::size_t u = 0; u < vertices.size(); ++u) ids.emplace(vertices[u], u);
    }
    std::sort(input.begin(), input.end(), [](const auto& a, const auto& b) {
        return std::tie(a.from, a.to, a.time) < std::tie(b.from, b.to, b.time);
    });
    for (const auto& edge : input) {
        const auto u = direct_ids ? std::size_t(edge.from) : ids.at(edge.from);
        const auto v = direct_ids ? std::size_t(edge.to) : ids.at(edge.to);
        if (edges.empty() || edges.back().from != u || edges.back().to != v)
            edges.push_back({u, v, {}});
        auto& times = edges.back().times;
        if (times.empty() || times.back() != edge.time) times.push_back(edge.time);
    }
    out_offsets.assign(vertices.size() + 1, 0);
    in_offsets.assign(vertices.size() + 1, 0);
    for (const auto& edge : edges) {
        ++out_offsets[edge.from + 1];
        ++in_offsets[edge.to + 1];
    }
    std::partial_sum(out_offsets.begin(), out_offsets.end(), out_offsets.begin());
    std::partial_sum(in_offsets.begin(), in_offsets.end(), in_offsets.begin());
    in_edges.resize(edges.size());
    auto cursor = in_offsets;
    for (std::size_t e = 0; e < edges.size(); ++e) in_edges[cursor[edges[e].to]++] = e;
}

Graph Graph::load(const std::string& filename) {
    std::ifstream file(filename);
    if (!file) throw std::runtime_error("cannot open graph: " + filename);
    std::vector<InputEdge> input;
    std::string line;
    std::size_t number = 0;
    while (std::getline(file, line)) {
        ++number;
        const auto comment = line.find('#');
        if (comment != std::string::npos) line.resize(comment);
        std::istringstream row(line);
        row >> std::ws;
        if (row.eof()) continue;
        InputEdge edge;
        std::string extra;
        if (!(row >> edge.from >> edge.to >> edge.time) || row >> extra)
            throw std::runtime_error("graph line " + std::to_string(number) +
                                     ": expected source target timestamp");
        input.push_back(edge);
    }
    if (file.bad()) throw std::runtime_error("error reading graph: " + filename);
    return Graph(std::move(input));
}

std::uint64_t enumerate(const Graph& graph, const Query& query,
                        const std::function<void(const Path&)>& emit) {
    return Engine(graph, query, emit).run();
}

} // namespace tpath
