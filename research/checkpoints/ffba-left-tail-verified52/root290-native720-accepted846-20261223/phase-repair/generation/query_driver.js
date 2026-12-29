function runHighThreeCertificateQuery(state, request, packedMemo) {
  "use strict";
  const namespace = "tail-f228-phase26-phase28-proof-20261223-v1";
  if (!state || state.namespace !== namespace || state.origin !== "EMPTY_NEW_NAMESPACE" ||
      !Array.isArray(state.nodes) || !Array.isArray(state.completedQueries)) {
    throw Error("Wrong or missing fresh proof namespace");
  }
  const target = [10,6,5,4,5,6,6,12];
  let key, word, parameters;
  if (request.kind === "outer") {
    if (request.port !== 0 && request.port !== 1) throw Error("Outer port");
    key = "phase28:" + request.port;
    word = target;
    parameters = [1,0,0,request.port,7+request.port];
  } else if (request.kind === "inner") {
    if (request.port !== 0 && request.port !== 1 ||
        !Array.isArray(request.word) || request.word.length !== 8 ||
        request.word.some(x => !Number.isInteger(x) || x < 0 || x > 18)) {
      throw Error("Inner fixed-word domain");
    }
    const wordKey = request.word.join(",");
    if (!state.necessaryWords || !Object.prototype.hasOwnProperty.call(state.necessaryWords,wordKey) ||
        typeof state.necessaryArtifact !== "string" || !/^[0-9a-f]{40}$/.test(state.necessaryArtifact)) {
      throw Error("Inner query lacks durable outer-row necessity");
    }
    key = "phase26:" + wordKey + ":" + request.port;
    word = request.word.slice();
    // Both phase26 summands have pad0; the general inv helper would change the second pad.
    parameters = [0,0,0,request.port,0];
  } else {
    throw Error("Query outside the two-root proof obligation");
  }
  if (state.completedQueries.some(q => q.key === key)) throw Error("Completed proof query replay");
  const start = state.nodes.length;
  const engine = packedMemo(state.nodes);
  const root = engine.pp(word,[],...parameters);
  const query = {key,kind:request.kind,port:request.port,word,seed:[],parameters,root,
    node_start:start,node_end:state.nodes.length,row_count:state.nodes[root][8]};
  state.completedQueries.push(query);
  return {schema:"p196-high-three-proof-node-chunk/v1",namespace,engine:"776e60cbf7154fadbac578685091218164704bd2",
    query,new_nodes:state.nodes.slice(start),previous_node_count:start,
    complete_generated_nodes:true,qualification:"New certificate construction for the failed f228 proof only; no closing-census or accepted-proof query."};
}
