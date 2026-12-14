// Lean-PF extension to the LAMM MIT atlas. Edges retain the kernel export's direction.
export function references(proofs) {
  const nodes = new Map(proofs.nodes.map(n=>[n.id,n]));
  const direct = new Map(), users = new Map();
  for (const id of nodes.keys()) {
    direct.set(id,[]);
    users.set(id,[]);
  }
  for (const edge of proofs.edges) {
    direct.get(edge.source).push(edge);
    users.get(edge.target).push(edge);
  }
  function closure(id) {
    const seen=new Set([id]);
    for (const name of seen) for (const edge of direct.get(name)) seen.add(edge.target);
    seen.delete(id);
    return seen;
  }
  return {nodes,direct,users,closure};
}
