//! The topological order of the marked nodes (`cycles::topo_order`) on small graphs: an edge to a
//! node already finished, a cycle among unmarked nodes, and one among marked nodes.

use pruvo_parser::cycles::topo_order;

#[test]
fn orders_and_cycles() {
    // Edges 1 -> 0 and 2 -> 2.
    let g: Vec<Vec<usize>> = vec![vec![], vec![0], vec![2]];
    // Only 0 and 1 marked: 0 finishes before 1, and the loop at 2 is not looked at.
    assert_eq!(topo_order(&g, &[true, true, false]).0, Some(vec![0, 1]));
    // All marked: the loop at 2 is a marked cycle, found after part of the order is listed.
    assert_eq!(topo_order(&g, &[true, true, true]).0, None);
    // A longer cycle among marked nodes.
    let h: Vec<Vec<usize>> = vec![vec![1], vec![2], vec![0]];
    assert_eq!(topo_order(&h, &[true, true, true]).0, None);
    // A chain, listed from its end.
    let k: Vec<Vec<usize>> = vec![vec![1], vec![2], vec![]];
    assert_eq!(topo_order(&k, &[true, true, true]).0, Some(vec![2, 1, 0]));
}
