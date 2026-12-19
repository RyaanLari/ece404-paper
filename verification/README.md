# Reproduce the example

The fast check needs Python 3.12 and NumPy 2 (tested with 2.3.5). From this directory run

~~~sh
python -B check.py
~~~

The reference output is in checks.txt. The program reconstructs the graph, checks 24 small graphs against direct enumeration, checks the given rank-14 ordering, and evaluates the signed flip-count polynomial with integer coefficients. It verifies the rational crossing brackets and the three mask examples. The decimal reference values are rounded for display.

The program groups bit strings by how often adjacent bits differ. Each right half has a first bit and a count of internal flips. For each such group a Walsh transform combines its internal signs with every crossing-edge phase. The left half selects one transform entry. The count for the join increases by one if the boundary bits differ. The 38 signed totals determine the unmasked expectation for every flip probability. No random sampling enters this calculation. The 24 small validation graphs use a fixed NumPy seed.

Run the following separate check to construct the actual amplitude and probability matrices on short chains and test the twelve-draw calculation.

~~~sh
python -B direct.py
~~~

## Search all orders

The separate all-order calculation takes longer. It verifies the lower bound that the fast check takes as input. The graph header records the number of vertices, edges, search cap and symmetry period. With a C++17 compiler and a POSIX shell, run

~~~sh
g++ -std=c++17 -O3 -march=native width.cpp -o width
python -B order_test.py ./width
for cap in 14 13
do
    sed "1s/ 13 / $cap /" graph38.txt | ./width 2> "middle-$cap.txt"
done > obtained.txt
diff -u width38.txt obtained.txt
~~~

Keep assertions enabled. At cap 14 the search stops after finding an order. At cap 13 it exhausts the balanced cuts up to the indicated symmetries. The five remaining representatives admit no required pair of nested chains. An empty diff confirms that the full calculation reproduced the saved output.

For each candidate order the width is the largest rank, over the binary field, of the adjacency matrix from a prefix to the remaining vertices. A rotation by two sites is a graph symmetry. Swapping sides transposes that matrix. The search keeps one representative of each orbit of balanced cuts. Every order must have one of these cuts up to symmetry.

On each side, the search removes one site at a time. Each smaller set must still have cut rank at most the cap. Once the set size is at most the cap, every remaining removal is valid. The two chains join to form a complete order precisely when both sides succeed. The program may skip the second side if the first already fails.

The small-graph test compares this procedure against all permutations on four graphs with six or eight sites. It measures rank independently by counting the distinct binary sums of rows. Two of these graphs admit a rank-two middle cut but no complete order of width two.
