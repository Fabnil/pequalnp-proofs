from pathlib import Path


workspace = Path(__file__).resolve().parent
source = (workspace / "affine_rectangle_swap.cpp").read_text()
source = source.replace(
    "for(uint32_t old:before) if(old&z) masks.insert(old&z);",
    """for (uint32_t old : before) {
                const uint32_t common = old & z;
                if (__builtin_popcount(common) >= 7) masks.insert(common);
            }""",
)
source = source.replace("masks.size()>650000", "masks.size()>2400000")
source = source.replace(
    "if(box.rows){",
    """const int area = __builtin_popcount(box.rows) * __builtin_popcount(box.cols);
            if (area >= 48 || std::find(source.begin(), source.end(), col) != source.end()) {""",
)
source = source.replace(
    "    if(best!=0)return 1;",
    """    if (best != 0) {
        std::ofstream near(argv[2] + std::string(".near"));
        for (int id : bestChoice) {
            near << data.boxes[id].rows << ' ' << data.boxes[id].cols << '\\n';
        }
        return 1;
    }""",
)
source = source.replace(
    "int main(int argc,char** argv){",
    "int main(int argc,char** argv) try {",
)
source += """catch (const std::exception& error) {
    std::cerr << error.what() << '\\n';
    return 1;
}
"""
(workspace / "L10009-swap.cpp").write_text(source)
