from pathlib import Path


workspace = Path(__file__).resolve().parent
source = (workspace / "L10009_multiplier.cpp").read_text()
source = source.replace("3> masks;", "5> masks;")
source = source.replace("uint32_t permute(uint32_t mask, int shift)", "uint32_t permute(uint32_t mask, const std::array<int, 31>& action)")
source = source.replace("((5 * position + shift) % 31)", "action[position]")
start = source.index("    if (argc != 5")
end = source.index("    std::array<int, 31 * 31> classes", start)
source = source[:start] + """    if (argc != 6) return 2;
    constexpr int fixedSlots = 4;
    constexpr int order = 5;
    constexpr int slots = 7;
    std::ifstream input(argv[1]);
    const Instance matrix(input);
    std::ifstream action(argv[5]);
    int actionOrder;
    std::array<int, 31> pointAction, columnAction;
    action >> actionOrder;
    for (auto& i : pointAction) action >> i;
    for (auto& i : columnAction) action >> i;
    if (!action || actionOrder != order) return 2;
    for (int i = 0; i < 31; ++i)
        if (permute(matrix.zeros[i], columnAction) != matrix.zeros[pointAction[i]]) return 2;
""" + source[end:]
source = source.replace("t < 3; ++t", "t < order; ++t")
source = source.replace("i = 5 * i % 31;", "i = pointAction[i];")
source = source.replace("j = (5 * j + columnShift) % 31;", "j = columnAction[j];")
begin = source.index("    for (const Rectangle& rectangle : matrix.boxes)")
finish = source.index("        const int index = int(orbits.size());", begin)
source = source[:begin] + """    std::vector<Rectangle> rectangles = matrix.boxes;
    std::unordered_set<uint32_t> invariant{0};
    for (int j = 0; j < 31; ++j) {
        uint32_t cycle = 0;
        for (int k = j, t = 0; t < order; ++t, k = columnAction[k])
            cycle |= uint32_t(1) << k;
        std::vector<uint32_t> previous(invariant.begin(), invariant.end());
        for (uint32_t set : previous) invariant.insert(set | cycle);
    }
    for (uint32_t b : invariant) {
        if (!b || matrix.index.count(b)) continue;
        Rectangle fixed{0, b, {}};
        uint32_t closure = (uint32_t(1) << 31) - 1;
        for (int i = 0; i < 31; ++i) {
            if ((matrix.zeros[i] & b) != b) continue;
            fixed.rows |= uint32_t(1) << i;
            closure &= matrix.zeros[i];
            for (uint32_t values = b; values; values &= values - 1)
                add(fixed.cells, 31 * i + __builtin_ctz(values));
        }
        if (fixed.rows != 0 && closure == b) rectangles.push_back(fixed);
    }
    for (const Rectangle& rectangle : rectangles) {
        const uint32_t col1 = permute(rectangle.cols, columnAction);
        Orbit orbit;
        orbit.size = rectangle.cols == col1 ? 1 : order;
        uint32_t row = rectangle.rows, col = rectangle.cols;
        bool representative = true;
        for (int t = 0; t < orbit.size; ++t) {
            orbit.masks[t] = {row, col};
            representative &= col >= rectangle.cols;
            row = permute(row, pointAction);
            col = permute(col, columnAction);
        }
        if (!representative) continue;
        cells(rectangle.cells, matrix.length, [&](int c) {
            const int id = classes[c];
            if (id < 0) throw std::runtime_error("Nonzero cell in quotient");
            orbit.classes[id / 64] |= uint64_t(1) << (id % 64);
        });
        const int kind = orbit.size == 1 ? 0 : 1;
        if (kind == 1 && quotient_count(orbit.classes) < 37) continue;
""" + source[finish:]
(workspace / "L10009-elation.cpp").write_text(source)
