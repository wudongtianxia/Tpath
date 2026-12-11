#pragma once

#include <cstdint>
#include <functional>
#include <string>
#include <unordered_map>
#include <vector>

namespace tpath {

using Vertex = std::int64_t;
using Time = std::int64_t;

struct InputEdge { Vertex from, to; Time time; };
struct Edge { std::size_t from, to; std::vector<Time> times; };

class Graph {
public:
    explicit Graph(std::vector<InputEdge> input);
    static Graph load(const std::string& filename);

    std::vector<Vertex> vertices;
    std::unordered_map<Vertex, std::size_t> ids;
    bool direct_ids = false;
    std::vector<Edge> edges;
    std::vector<std::size_t> out_offsets, in_offsets, in_edges;
};

struct Query { Vertex source, target; std::size_t max_hops; Time max_span; };
struct Path { std::vector<Vertex> vertices; std::vector<Time> times; };

// The callback receives each complete path before enumeration continues.
std::uint64_t enumerate(const Graph& graph, const Query& query,
                        const std::function<void(const Path&)>& emit = {});

} // namespace tpath
