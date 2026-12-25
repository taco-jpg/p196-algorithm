// Saved-data analysis only; no transition oracle or candidate enumeration.
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const exitTail=[[1,0,0],[0,1,0],[1,0,0],[1,0,0],[0,0,9],[1,1,0],[1,1,0],[0,0,0]];
const lowTail=[[0,1,0],[1,0,0],[0,0,0],[1,0,0],[1,0,3],[1,0,0],[1,1,0],[0,0,0]];
export function classify(s){
  if(!Array.isArray(s)||s.length!==10||s.some(r=>!Array.isArray(r)||r.length!==3||
    r.some(x=>!Number.isSafeInteger(x)||x<0)||r[0]>1||r[1]>1||r[2]>9))
    throw Error("invalid saved state");
  if(same(s.slice(2),exitTail)&&[[1,1,2],[0,1,3]].some(p=>same(s[1],p)))
    return "m6_exit_extended";
  if(same(s.slice(2),exitTail)&&same(s[1],[1,0,1])&&s[0][2]>=7)
    return "m6_exit_Rdelay";
  if(same(s.slice(2),lowTail)&&same(s[1],[1,0,1]))return "m6_lowH";
  if(s[6][2]<=2&&same(s[7],[0,1,0])&&s[8][0]===1&&
    s[8][2]===4+s[8][1]&&same(s[9],[0,1,0]))
    return "m6_highG";
  if(same(s[7],[1,0,0])&&s[8][0]===0&&s[8][2]===5+s[8][1]&&
    same(s[9],[1,0,0]))return "m6_lowF";
  if(s[0][2]>=5&&same(s[1],[0,0,9])&&
    same(s.slice(2,6),[[1,1,0],[1,0,0],[0,1,0],[1,1,0]])&&
    s[6][0]===1&&s[6][2]===8+s[6][1]&&
    same(s.slice(7),[[1,1,0],[1,1,0],[0,0,0]]))
    return "m6_thirteen";
  return null;
}
export function applyFinite(cert,prior){
  if(cert.m!==6||cert.b!==0)throw Error("wrong family");
  for(const [i,es] of cert.edges.entries())for(const e of es)
    if(!cert.nodes[e.to]||cert.nodes[e.to].depth!==cert.nodes[i].depth+1)
      throw Error("invalid original edge");
  const old=new Set(cert.nodes.flatMap((n,i)=>
    n.status==="REJECTED_WITH_COMPLETE_ROW_AND_CUT_GUARD"?[i]:[]));
  const before=new Set([...old,...prior.direct_rejections.map(n=>n.index),
    ...prior.backward_rejections.map(n=>n.index)]),after=new Set(before),matches=[];
  for(let index=0;index<cert.nodes.length;index++){
    const n=cert.nodes[index],reason=classify(JSON.parse(n.state));
    if(!reason||after.has(index))continue;
    const columns=(reason==="m6_exit_Rdelay"||reason==="m6_highG"||reason==="m6_lowF"||reason==="m6_thirteen")?1:2,minWidth=columns===1?47:48;
    if(!Number.isSafeInteger(n.depth)||n.depth<0||n.depth>23||
      n.depth+columns-1>=minWidth)throw Error("missing actual column guard");
    after.add(index);matches.push({...n,index,reason,required_columns:columns});
  }
  const backward=[],order=cert.nodes.map((n,i)=>i).sort((a,b)=>
    cert.nodes[b].depth-cert.nodes[a].depth);
  for(const i of order){
    if(after.has(i)||cert.nodes[i].status!=="EXPANDED_COMPLETE_SAVED_ROW")continue;
    const es=cert.edges[i];
    if(es.length&&es.every(e=>after.has(e.to))){
      after.add(i);backward.push({index:i,...cert.nodes[i],targets:es.map(e=>e.to)});
    }
  }
  function counts(set){
    const u=cert.nodes.filter((n,i)=>!set.has(i)&&n.status==="UNKNOWN_OUTGOING_BEFORE_REQUIRED_CUT"),
      b=cert.nodes.filter((n,i)=>!set.has(i)&&n.status==="SURVIVES_REQUIRED_PHYSICAL_CUT");
    return {unknown:u.length,unknown_mask7:u.filter(n=>n.mask===7).length,
      boundary:b.length,boundary_mask7:b.filter(n=>n.mask===7).length,
      rejected_seeds:cert.roots.filter(i=>set.has(i)).length,seed_count:cert.seed_count};
  }
  const result={before:counts(before),after:counts(after),direct_matches:matches,
    backward_rejections:backward};
  if(JSON.stringify(result.before)!==JSON.stringify({unknown:682,unknown_mask7:300,
    boundary:150,boundary_mask7:15,rejected_seeds:253,seed_count:351}))
    throw Error("wrong prior overlay");
  return result;
}
export function applyGraph(graph,priorRules){
  const removed=new Set(graph.nodes.flatMap((n,i)=>
    priorRules(JSON.parse(n.state)).length?[i]:[]));
  if([...removed].some(i=>graph.edges[i].length))throw Error("nonempty prior match");
  const added=graph.nodes.flatMap((n,index)=>{
    const reason=classify(JSON.parse(n.state));
    return reason?[{index,...n,reason,outdegree:graph.edges[index].length}]:[];
  });
  if(added.some(n=>n.outdegree))throw Error("new match has queried outgoing edges");
  const before=graph.unknown_records.filter(n=>!removed.has(n.index)),
    ids=new Set(added.map(n=>n.index)),after=before.filter(n=>!ids.has(n.index));
  return {baseline_removed:removed.size,
    before:{unknown:before.length,mask7:before.filter(n=>n.mask===7).length},
    new_matches:added,
    after:{unknown:after.length,mask7:after.filter(n=>n.mask===7).length}};
}
