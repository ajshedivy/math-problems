# connected graphs with 2..n vertices (n <= 7) in graph6 format. usage: python3 make_graphs.py n > graphs.g6
import sys, networkx as nx
from networkx.generators.atlas import graph_atlas_g
for g in graph_atlas_g():
    if 2 <= g.number_of_nodes() <= int(sys.argv[1]) and nx.is_connected(g):
        print(nx.to_graph6_bytes(nx.convert_node_labels_to_integers(g), header=False).decode().strip())
