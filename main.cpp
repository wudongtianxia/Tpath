#include "tpath.hpp"

#include <exception>
#include <iostream>
#include <string>

int main(int argc, char** argv) {
    if (argc != 6) {
        std::cerr << "Usage: tpath GRAPH SOURCE TARGET MAX_HOPS MAX_SPAN\n";
        return 2;
    }
    try {
        const auto graph = tpath::Graph::load(argv[1]);
        const tpath::Query query{std::stoll(argv[2]), std::stoll(argv[3]),
                                 std::stoull(argv[4]), std::stoll(argv[5])};
        const auto count = tpath::enumerate(graph, query, [](const tpath::Path& path) {
            for (std::size_t i = 0; i < path.times.size(); ++i) {
                if (i) std::cout << ' ';
                std::cout << path.vertices[i] << " -( " << path.times[i] << " )-> "
                          << path.vertices[i+1];
            }
            std::cout << '\n';
        });
        std::cout << "Total paths: " << count << '\n';
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
