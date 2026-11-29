#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>

struct Cell { int row, col; };
struct Rectangle { uint32_t rows, cols; };
using Clock = std::chrono::steady_clock;

class CellGraph {
public:
    CellGraph(int r, int c, std::vector<uint32_t> data) : nrows(r), ncols(c), ones(std::move(data)) {
        for (int p = 0; p < nrows; ++p)
            for (int l = 0; l < ncols; ++l)
                if (!incident(p,l)) cells.push_back({p,l});
        adjacent.resize(cells.size());
        for (int a = 0; a < int(cells.size()); ++a) {
            for (int b = 0; b < a; ++b) {
                if (incident(cells[a].row,cells[b].col) || incident(cells[b].row,cells[a].col)) {
                    adjacent[a].push_back(b);
                    adjacent[b].push_back(a);
                }
            }
        }
    }
    bool incident(int p, int l) const { return (ones[p] >> l) & 1U; }
    bool hits(const Rectangle& box, const Cell& cell) const {
        return ((box.rows >> cell.row) & 1U) && ((box.cols >> cell.col) & 1U);
    }
    std::vector<Rectangle> rectangles(const std::vector<int>& coloring, int k) const {
        std::vector<Rectangle> result(k,{0,0});
        for (int i = 0; i < int(cells.size()); ++i) {
            result[coloring[i]].rows |= 1U << cells[i].row;
            result[coloring[i]].cols |= 1U << cells[i].col;
        }
        for (const auto& box : result) {
            for (int row = 0; row < nrows; ++row)
                if (((box.rows >> row) & 1U) && (ones[row] & box.cols))
                    throw std::runtime_error("The coloring contains an incompatible pair");
        }
        result.erase(std::remove_if(result.begin(),result.end(),
                     [](const Rectangle& a){ return a.rows==0 || a.cols==0; }),result.end());
        return result;
    }
    int nrows,ncols;
    std::vector<uint32_t> ones;
    std::vector<Cell> cells;
    std::vector<std::vector<int>> adjacent;
};

class Search {
public:
    Search(const CellGraph& g, int k, std::mt19937& random)
        : graph(g), colors(k), rng(random), assignment(g.cells.size()),
          neighborCount(g.cells.size()*k), forbidden(g.cells.size()*k) {}

    void start(const std::vector<Rectangle>& seed, bool preserve) {
        std::fill(neighborCount.begin(),neighborCount.end(),0);
        std::fill(forbidden.begin(),forbidden.end(),0);
        std::fill(assignment.begin(),assignment.end(),-1);
        cost = 0;
        std::vector<int> selected(seed.size()), order(graph.cells.size());
        std::iota(selected.begin(),selected.end(),0);
        std::iota(order.begin(),order.end(),0);
        std::shuffle(selected.begin(),selected.end(),rng);
        std::shuffle(order.begin(),order.end(),rng);
        if (preserve) {
            for (int u : order) {
                for (int c = 0; c < colors && c < int(selected.size()); ++c) {
                    if (graph.hits(seed[selected[c]],graph.cells[u])) {
                        move(u,c);
                        break;
                    }
                }
            }
        }
        for (int u : order) {
            if (assignment[u] >= 0) continue;
            int best = std::numeric_limits<int>::max(), chosen = 0, ties = 0;
            for (int c = 0; c < colors; ++c) {
                const int count = at(u,c);
                if (count < best) { best=count; chosen=c; ties=1; }
                else if (count == best && rng()%++ties == 0) chosen=c;
            }
            move(u,chosen);
        }
    }

    void restore(const std::vector<int>& snapshot) {
        std::fill(neighborCount.begin(),neighborCount.end(),0);
        std::fill(forbidden.begin(),forbidden.end(),0);
        std::fill(assignment.begin(),assignment.end(),-1);
        cost=0;
        for (int u=0; u<int(snapshot.size()); ++u) move(u,snapshot[u]);
    }

    bool tick(int iteration, int bestOverall) {
        int bestDelta=std::numeric_limits<int>::max(), vertex=-1, color=-1;
        int conflictVertices=0, ties=0;
        for (int u=0; u<int(assignment.size()); ++u) {
            const int old=assignment[u], oldCount=at(u,old);
            if (oldCount==0) continue;
            ++conflictVertices;
            for (int c=0; c<colors; ++c) {
                if (c==old) continue;
                const int delta=at(u,c)-oldCount;
                if (forbidden[u*colors+c]>iteration && cost+delta>=bestOverall) continue;
                if (delta<bestDelta) { bestDelta=delta; vertex=u; color=c; ties=1; }
                else if (delta==bestDelta && rng()%++ties==0) { vertex=u; color=c; }
            }
        }
        if (vertex<0) return false;
        const int old=assignment[vertex];
        move(vertex,color);
        forbidden[vertex*colors+old]=iteration+5+int(rng()%13)+conflictVertices/3;
        return true;
    }

    void shake(int count) {
        std::fill(forbidden.begin(),forbidden.end(),0);
        for (int i=0; i<count; ++i) {
            int u=rng()%assignment.size();
            int c=(assignment[u]+1+rng()%(colors-1))%colors;
            move(u,c);
        }
    }

    int cost=0;
    const CellGraph& graph;
    const int colors;
    std::mt19937& rng;
    std::vector<int> assignment;

private:
    std::vector<int> neighborCount,forbidden;
    int at(int u,int c) const { return neighborCount[u*colors+c]; }
    void move(int u,int after) {
        const int before=assignment[u];
        if (before==after) return;
        cost+=at(u,after)-(before>=0 ? at(u,before) : 0);
        assignment[u]=after;
        for (int v : graph.adjacent[u]) {
            if (before>=0) --neighborCount[v*colors+before];
            ++neighborCount[v*colors+after];
        }
    }
};

int main(int argc,char** argv) {
    if (argc!=6) return 2;
    std::ifstream input(argv[1]);
    const std::string output(argv[2]);
    const int target=std::stoi(argv[3]), seconds=std::stoi(argv[4]);
    std::mt19937 rng(std::stoul(argv[5]));
    int n,m;
    input >> n >> m;
    if (n<1 || n>31 || m<1 || m>31 || target<2 || seconds<1) return 3;
    std::vector<uint32_t> matrix(n);
    for (auto& row : matrix) input>>row;
    int num; input>>num;
    std::vector<Rectangle> seed(num);
    for (auto& box : seed) input>>box.rows>>box.cols;
    if (!input) return 4;
    CellGraph graph(n,m,matrix);
    for (const auto& cell : graph.cells) {
        if (!std::any_of(seed.begin(),seed.end(),[&](auto box){return graph.hits(box,cell);}))
            throw std::runtime_error("Initial cover misses a zero cell");
    }
    const auto deadline=Clock::now()+std::chrono::seconds(seconds);
    Search search(graph,target,rng);
    search.start(seed,true);
    int best=search.cost, lastBetter=0, restarts=0;
    std::vector<int> bestAssignment=search.assignment;
    int step=1;
    for (; Clock::now()<deadline && best!=0; ++step) {
        if (!search.tick(step,best)) search.shake(2);
        if (search.cost<best) {
            best=search.cost;
            bestAssignment=search.assignment;
            lastBetter=step;
            if (best<=12) std::cout << target << " rectangles, conflicts " << best << " after " << step << " moves" << std::endl;
        }
        if (step-lastBetter>13000) {
            if (++restarts%5==0) search.start(seed,restarts%10==0);
            else { search.restore(bestAssignment); search.shake(5+restarts%7); }
            lastBetter=step;
        }
    }
    std::cout << "Colors " << target << ", best conflicts " << best << ", moves " << step-1 << std::endl;
    if (best!=0) return 1;
    auto result=graph.rectangles(bestAssignment,target);
    std::ofstream out(output);
    out << '[';
    for (size_t i=0; i<result.size(); ++i) {
        if (i) out<<", ";
        out<<'['<<result[i].rows<<", "<<result[i].cols<<']';
    }
    out<<"]\n";
    return out ? 0 : 5;
}
