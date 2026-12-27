"use strict";
/* Pure DATA reconstruction. No Lean, host, subprocess or network operation. */
function build(input){
 const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")();
 const P=new Function(input.parser+";return{decl,compact,trimComments};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const checks=[];function check(id,ok,evidence){checks.push({id,pass:!!ok,evidence:evidence===undefined?null:evidence});if(!ok)throw Error(id+": "+JSON.stringify(evidence));}
 const C=input.construction,S=input.source,A=input.audit;
 const context=Object.fromEntries(input.contexts.map(x=>[x.path,x]));
 for(const x of input.contexts)check("complete-context-pin:"+x.path,["bytes","sha256","git_blob"].every(k=>pin(x.text)[k]===x.pin[k]),x.pin);
 function ctx(suffix){const x=input.contexts.find(x=>x.path.endsWith(suffix));if(!x)throw Error("context missing "+suffix);return x.text;}
 const foundation=ctx("/LychrelDigitSums.lean"),invSource=ctx("/PrefixInverse.lean"),certSource=ctx("/PrefixCertificate.lean"),actualSource=ctx("/ActualPrefix.lean"),obstruction=ctx("/PrefixObstruction.lean"),fiveSource=ctx("/EarlierFiveAncestryCuts.lean");
 const six=ctx("/OlderThirdSixPrefixHistoryCuts.lean.txt");
 function declaration(s,marker){
  const start=s.indexOf(marker);if(start<0)throw Error("missing declaration "+marker);
  const next=s.slice(start+marker.length).search(/\n(?:private )?(?:theorem|def|abbrev) /);
  return s.slice(start,next<0?s.length:start+marker.length+next).trimEnd()+"\n";
 }
 check("source-reconstructed",S===C.prelude+C.certificatePrelude+C.helpers+C.numericType+C.numericProof+C.actualType+C.actualProof+C.suffix);
 check("source-pin",eq(pin(S),input.pins.source));
 check("audit-pin",eq(pin(A),input.pins.audit));
 check("metadata-pin",eq(pin(JSON.stringify(input.metadata,null,2)+"\n"),input.pins.metadata));
 for(const [name,marker]of[["sixWidthConflict","def sixWidthConflict"],["conflict_width_seven","private theorem conflict_width_seven"],["numeric_six_time_le_rank","private theorem numeric_six_time_le_rank"]]){
  const original=declaration(six,marker);
  check("exact-original-copy:"+name,original===input.literal_copies[name]);
  const newMarker=name==="sixWidthConflict"?"private "+marker:marker;
  const current=declaration(S,newMarker);
  check("exact-current-copy:"+name,current===(name==="sixWidthConflict"?"private "+original:original));
 }
 const d8=P.decl(S,"theorem numeric_after_four_no_surviving_first_six");
 const d5=P.decl(S,"theorem actual196_no_surviving_first_six");
 const a8=P.decl(A,"example"),a5=P.decl(A,"example",a8.start+7);
 const names8=["n","t","hn","ht","d","L","hd","hL"],names5=["t","d","L","hd","hL"];
 for(const [label,d,a,names,i]of[["numeric8",d8,a8,names8,0],["actual5",d5,a5,names5,1]]){
  check(label+"-exact-arguments",eq(d.names,names),d.names);
  check(label+"-literal-audit-domain",d.domain===a.domain);
  check(label+"-literal-audit-result",d.result===a.result);
  check(label+"-metadata-type",d.header===input.metadata.endpoints[i].full_type);
  check(label+"-metadata-args",eq(d.names,input.metadata.endpoints[i].arguments));
 }
 const conclusion="wordPrefix(columnSumdL)6≠[15,7,6,4,9,10]∧wordPrefix(columnSumdL)6≠[15,7,6,4,9,11]";
 check("both-F5-roots-retained",P.compact(d8.result)===conclusion&&P.compact(d5.result)===conclusion);
 check("generic-positive-start",P.compact(d8.groups.find(x=>x.names[0]==="hn").type)==="0<n");
 check("generic-four-step-age",P.compact(d8.groups.find(x=>x.names[0]==="ht").type)==="4≤t");
 check("generic-six-column-room",P.compact(d8.groups.find(x=>x.names[0]==="hL").type)==="6≤L");
 check("actual-no-extra-age-input",!d5.names.includes("ht"));
 check("actual-same-196-orbit",P.compact(d5.groups.find(x=>x.names[0]==="hd").type)==="Canonical(orbit196t)dL");
 check("actual-six-column-room",P.compact(d5.groups.find(x=>x.names[0]==="hL").type)==="6≤L");
 check("two-public-endpoints",(S.match(/^theorem /gm)||[]).length===2);
 check("two-complete-audit-examples",(A.match(/^example/gm)||[]).length===2);
 check("two-source-axiom-queries",(S.match(/^#print axioms /gm)||[]).length===2);
 check("two-audit-axiom-queries",(A.match(/^#print axioms /gm)||[]).length===2);
 const imports=[...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 check("accepted-import-only",eq(imports,["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"]));
 check("audit-import",A.startsWith("import "+C.module+"\n"));
 for(const [name,value]of Object.entries(input.metadata.options)){
  check("source-option:"+name,S.includes("set_option "+name+" "+value));
  check("audit-option:"+name,A.includes("set_option "+name+" "+value));
 }
 const stripped=P.trimComments(S+"\n"+A);
 check("no-holes-or-axioms",!/(?:\bsorry\b|\badmit\b|^axiom\b|native_decide|#eval|^unsafe\b)/m.test(stripped));
 check("no-broad-normalization",!/(?:simp_all|by_contra)/.test(stripped));
 check("no-five-prefix-certificate-copy",!S.includes("firstEarlierPrefixes")&&!S.includes("shortWidthConflict")&&!S.includes("numeric_time_le_rank (tree"));
 check("no-extra-actual24-wrapper",(S.match(/Canonical \(orbit 196/g)||[]).length<5&&!S.includes("actual196_first_older_rank"));
 check("exact-six-row-proofs",(S.match(/private theorem row_\d{3}/g)||[]).length===6);
 check("closed-root-lookup-proofs",(S.match(/\(congrArg \(lookup rankTree\) hPrefix\)\.trans \(by decide\)/g)||[]).length===2);
 check("private-six-transfer-twice",(C.numericProof.match(/numeric_six_time_le_rank/g)||[]).length===2);
 check("actual-uses-full-eight-api",C.actualProof.includes("numeric_after_four_no_surviving_first_six 196 t (by decide) ht d L hd hL"));
 const iter=new Function(input.iterative_inverse_program+";return prefixPaths;")();
 const recursive=new Function(input.recursive_inverse_program+";return exactPrefixPredecessors;")();
 const graph=input.graph,rankMap=new Map(input.ranks.map(x=>[x.word.join(","),x.rank]));
 check("exact-two-roots",eq(graph.roots,[[15,7,6,4,9,10],[15,7,6,4,9,11]]));
 check("six-nodes",graph.nodes.length===6);
 check("five-distinct-edges",graph.nodes.reduce((s,x)=>s+x.next.length,0)===5);
 check("closed-frontier",graph.complete===true&&graph.open_frontier.length===0);
 const keys=new Set(graph.nodes.map(x=>x.word.join(",")));
 check("six-unique-nodes",keys.size===6);
 const computedNodes=[];
 for(const node of graph.nodes){
  const key=node.word.join(","),rows=iter(node.word),reverse=recursive(node.word);
  check("iterative-reconstruction:"+key,eq(rows,node.paths));
  check("independent-recursive-list:"+key,eq(reverse,rows.map(x=>x.word)));
  check("all-successors-retained:"+key,eq([...new Set(reverse.map(x=>x.join(",")))],node.next));
  check("node-six-columns:"+key,node.word.length===6);
  check("short-width-six-conflict:"+key,node.word[0]!==node.word[5]||node.word[1]!==node.word[4]||node.word[2]!==node.word[3]);
  for(const child of node.next){
   check("edge-closed:"+key+"->"+child,keys.has(child));
   check("edge-strict-rank:"+key+"->"+child,rankMap.get(child)<rankMap.get(key));
  }
  for(let n=0;n<rows.length;n++){
   const r=rows[n];check("nongrowing-edge:"+key+":"+n,r.clock===0);
   check("source-positive:"+key+":"+n,r.word[0]>0);
   check("actual-initial-carries:"+key+":"+n,r.low[0]===0&&r.back[0]===0);
   check("carry-vector-lengths:"+key+":"+n,r.low.length===7&&r.back.length===7);
   for(let i=0;i<6;i++){
    const a=r.word[i],lo=r.low[i],hi=r.back[i+1];
    check("source-bounds:"+key+":"+i,a>=0&&a<19&&lo>=0&&lo<2&&hi>=0&&hi<2);
    check("low-recurrence:"+key+":"+i,r.low[i+1]===Math.floor((a+lo)/10));
    check("reflected-recurrence:"+key+":"+i,r.back[i]===Math.floor((a+hi)/10));
    check("emission:"+key+":"+i,node.word[i]===(a+lo)%10+(a+hi)%10);
   }
  }
  computedNodes.push({word:node.word,rank:rankMap.get(key),complete_inverse:reverse,paths:rows});
 }
 check("both-root-rank-three",graph.roots.every(w=>rankMap.get(w.join(","))===3));
 check("terminal-two-prefix-empty",recursive([1,18]).length===0);
 check("terminal-six-prefix-empty",recursive([1,18,7,7,13,5]).length===0);
 const code=w=>w.reduce((a,d)=>19*a+d,1);
 function lookup(tree,w){
  if(tree.kind==="empty")return null;
  const k=code(w);
  if(k<tree.code)return lookup(tree.left,w);
  if(tree.code<k)return lookup(tree.right,w);
  return eq(w,tree.word)?tree.rank:null;
 }
 function walk(tree){
  if(tree.kind==="empty")return[];
  return [...walk(tree.left),tree,...walk(tree.right)];
 }
 const treeNodes=walk(input.tree);
 check("tree-six-nodes",treeNodes.length===6);
 for(const node of treeNodes){
  const k=node.word.join(",");
  check("literal-wordCode:"+k,node.code===code(node.word));
  check("exact-lookup:"+k,lookup(input.tree,node.word)===rankMap.get(k));
  const inverse=recursive(node.word);
  check("checkRow-complete:"+k,inverse.every(w=>lookup(input.tree,w)!==null&&lookup(input.tree,w)<node.rank));
  check("shape-certificate:"+k,node.word.length===6&&(node.word[0]!==node.word[5]||node.word[1]!==node.word[4]||node.word[2]!==node.word[3]));
 }
 function treeLean(t){return t.kind==="empty"?"RankTree.empty":"(RankTree.node "+t.code+" ["+t.word.join(",")+"] "+t.rank+"\n  "+treeLean(t.left).replaceAll("\n","\n  ")+"\n  "+treeLean(t.right).replaceAll("\n","\n  ")+")";}
 check("literal-rank-tree",C.certificatePrelude.includes("private def rankTree : RankTree :=\n  "+treeLean(input.tree)));
 const ordered=input.sorted_nodes,rowName=new Map(ordered.map((x,i)=>[x.code,"row_"+String(i).padStart(3,"0")]));
 function proof(t){return t.kind==="empty"?"True.intro":"⟨"+proof(t.left)+", "+rowName.get(t.code)+", "+proof(t.right)+"⟩";}
 check("checked-rows-complete-structural-proof",C.certificatePrelude.includes("  exact "+proof(input.tree)+"\n"));
 for(let i=0;i<ordered.length;i++){
  const x=ordered[i],name="row_"+String(i).padStart(3,"0");
  check("literal-decided-row:"+name,S.includes("checkRow rankTree SevenColumn.prefixPredecessors ["+x.word.join(",")+"] "+x.rank+" = true := by\n  decide"));
 }
 const rankCopy=input.literal_copies.numeric_six_time_le_rank;
 const boundaryCopy=input.literal_copies.conflict_width_seven;
 const spans=[
  "have hL7 := conflict_width_seven",
  "have hW6 : 6 ≤ W",
  "split at hw <;> omega",
  "wordPrefix (nextColumns q W) 6",
  "hagree 5 (by omega)",
  "actual_mem_prefixPredecessors q W 6 ha (by decide) (by omega)",
  "checkedRows_closed hrows hr hmem",
  "ih e W s he (by omega) hs"
 ];
 for(const s of spans)check("transport-scope:"+s,rankCopy.includes(s));
 check("width-six-boundary-actual-symmetry",boundaryCopy.includes("ha.2.2.2.1 0")&&boundaryCopy.includes("ha.2.2.2.1 1")&&boundaryCopy.includes("ha.2.2.2.1 2"));
 check("actual196-age-derived-from-width",C.actualProof.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&C.actualProof.includes("have ht : 4 ≤ t := by omega"));
 check("age-arithmetic-minimum",2*6-7>=4);
 for(const [name,args,text]of[
  ["actual_mem_prefixPredecessors",6,actualSource],["numeric196_width_bounds",1,foundation],
  ["canonical_columns_agree",7,obstruction],["representation_next",6,foundation],
  ["canonical_exists",2,foundation],["orbit_positive",3,foundation]]){
  const d=P.decl(text,"theorem "+name);
  check("accepted-api:"+name,d.names.length===args,{header:d.header,arguments:d.names});
 }
 check("accepted-inverse-complete-branches",invSource.includes("(noOverflowPred p 0 0).filter (fun s => 0 < s.headD 0) ++ overflowPred p"));
 check("accepted-rank-semantic-closure",certSource.includes("theorem checkedRows_closed")&&certSource.includes("checkRow_sound (lookup_all checked hp) hq"));
 check("five-source-used-as-import-only",fiveSource.includes("theorem numeric_time_le_rank")&&!S.includes("cutRoots : List Word"));
 const peer=JSON.parse(ctx("/INDEPENDENT_REVIEW.json"));
 check("copied-source-peer-pass",peer.passed===1766&&peer.failed===0&&peer.findings_count===25);
 check("source-only-status",input.metadata.status==="SOURCE_ONLY_UNCOMPILED"&&input.metadata.native===0&&input.metadata.axioms_observed===null);
 const findings=[
  "Both correlated first-family six-prefix roots are preserved as explicit distinct exclusions; no F5 case is discarded.",
  "The complete necessary-prefix graph has exactly six nodes and five edges, merging after the second transition. It has no open frontier or cycle.",
  "The exact inverse lists were reconstructed by two separately written DATA algorithms: iterative actual-carry states and the literal recursive noOverflowPred/overflowTailPred equations.",
  "Both original inverse branches, including growing predecessor tails and their terminal carry check, are evaluated. All five surviving edges happen to be nongrowing; this is a consequence rather than a premise.",
  "The unique first predecessors are[7,13,12,11,14,4] and[7,13,12,11,14,5]. Both reach[3,16,15,15,6,12], then[1,18,7,7,13,5], whose full inverse is empty.",
  "The last obstruction already occurs in the two-prefix[1,18]. The formal certificate still checks the entire six-prefix inverse, preserving its complete domain.",
  "Ranks are3,3,2,2,1,0. Each complete inverse edge has a strictly smaller rank, and the source's six row lemmas certify checkRow against the accepted original inverse.",
  "The rank-tree pivots are checked using the exact accepted base19 wordCode. Lookup checks the whole word; no injectivity or sortedness theorem is assumed.",
  "Every node conflicts with symmetry at width6. The copied actual boundary lemma derives target width>=7, so every genuine predecessor has width>=6 and the full inverse projection is justified.",
  "The private six-prefix induction and its boundary helper are literal copies from the independently reviewed source671d308. Their proof bodies were not rederived or advertised as an accepted public API.",
  "Only the copied sixWidthConflict definition's visibility changes to private. All three mathematical bodies remain exact; the new source stays native-pending.",
  "The positive-start full8 endpoint excludes both roots after four steps for any numeric reverse-and-add orbit, with its real width>=6 guard.",
  "The full5 actual196 endpoint derives the required age from the accepted numeric width upper bound and the SAME canonical current representation; it has no extra age or history premise.",
  "This is ready for Root's SAME p/P at t-8: its existing width bound discharges the only width input. No new witness or replacement for j/k/p is required.",
  "The original five-prefix51 certificate, the earlier rank2 module and the Root-owned actual24 consumer are not copied or imported by this source.",
  "Both complete literal public examples have no private rank or shape abbreviation in their types. Their axiom queries remain separate pending native outputs.",
  "The inverse graph is a necessary overapproximation until connected by the actual transport theorem. No full-word realization, positive occurrence, or resolution of the196 problem is asserted.",
  "All execution in this packet is DATA-only cloud JavaScript. No native run, original intake, host process, controller, ref or change to the frozen15 cohort occurred."
 ];
 const report={
  schema:"p196-first-older-six-prefix-author-report.v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY",
  source:pin(S),audit:pin(A),module:C.module,full_endpoint_count:2,public_argument_counts:[8,5],
  endpoints:input.metadata.endpoints,checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,results:checks,
  findings_count:findings.length,findings,complete_graph:computedNodes,root_ranks:[3,3],
  context_pins:input.contexts.map(x=>({path:x.path,status:x.status,pin:x.pin})),
  private_copy_source:input.metadata.copied_transport,scope:input.metadata.scope,
  actual_route:input.metadata.actual_attachment_route,executions:{cloud_data:true,host:false,native:false,refs:false},
  conclusion:"Both full8/full5 exclusion sources and the six complete inverse rows are ready for independent source review and future native verification."
 };
 return{
  "FirstOlderSixPrefixObstruction.lean.txt":S,
  "ImportedAudit.lean.txt":A,
  "ENDPOINTS.json":JSON.stringify(input.metadata,null,2)+"\n",
  "AUTHOR_REPORT.json":JSON.stringify(report,null,2)+"\n",
  "EXACT_GRAPH.json":JSON.stringify({schema:"p196-first-surviving-six-graph.v1",roots:graph.roots,nodes:computedNodes,complete:true,open_frontier:[],rank_tree:input.tree,root_ranks:[3,3],numeric_scope:"Necessary prefixes only; the Lean candidate connects them through actual width-preserving transport."},null,2)+"\n"
 };
}
if(typeof module!=="undefined")module.exports={build};
