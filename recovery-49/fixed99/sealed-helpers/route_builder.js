return function fixed99Routes(H,Q,V,selected,projections,knownPins,fixedPaths){
 const qmap=new Map(Q.tuples.map(q=>[q.index,q])),pm=new Map(projections.map(p=>[p.identity.git_blob,p])),kp=new Map(knownPins.map(p=>[p.git_blob,p])),fm=new Map(fixedPaths.map(x=>[x.tuple[2],x.path]));
 const slug=s=>s.replace(/([a-z0-9])([A-Z])/g,"$1-$2").replace(/([A-Z])([A-Z][a-z])/g,"$1-$2").toLowerCase().replace(/[^a-z0-9]+/g,"-").replace(/^-+|-+$/g,"");
 function topic(p,label){
  const s=(p+" "+label).toLowerCase(),a="research/automata/closed-safe-dfa/arithmetic-guard",d="research/orbit196/direct-overflow",f="research/orbit196/first-hit/terminal-carry",u="research/boundaries/uniform-caps/left-tail";
  if(/alternating-high-stock-splice/.test(s))return["research/automata/closed-safe-dfa/splicing/alternating-high-stock","alternating-high-stock"];
  if(/recurrent-mixed-loss/.test(s))return[a+"/recurrent-mixed-stock-loss","recurrent-mixed-stock-loss"];
  if(/cross-age-contact/.test(s))return["research/orbit196/first-hit/cross-age-contact","cross-age-contact"];
  if(/carryswitchoriginalpredecessor|profile.predecessor/.test(s))return[a+"/original-profile-predecessors","original-profile-predecessors"];
  if(/maximal.profile|carryswitchmaximal/.test(s))return[a+"/cofinal-maximal-profiles","cofinal-maximal-profiles"];
  if(/growth-quotient-return/.test(s))return["research/orbit196/growth-quotient/return-certificates","growth-quotient-return-certificates"];
  if(/literal-three-low/.test(s))return["research/orbit196/low-coefficients/three-low-recurrence","three-low-recurrence"];
  if(/ffba|left.tail|uniformlefttail/.test(s)){
   if(/global.rank|globalrank/.test(s))return[u+"/global-rank-transport","global-rank-transport"];
   if(/generic.nine|genericnine/.test(s))return[u+"/nine-carry-transfer","nine-carry-transfer"];
   return[u+"/padded-original-transfer","padded-original-transfer"];
  }
  if(/2fda|native13[5-8]|checkpoint162/.test(s)){
   if(/c2bone|c2-b-one|high.return|highreturn|eighteenth-thirteen|eighteenthirteen|ninethirteennine/.test(s))return[f+"/return-history","terminal-return-history"];
   if(/sixteenfourteen|sixteen-fourteen|one-sixteen/.test(s))return[f+"/sixteen-fourteen-incoming","sixteen-fourteen-incoming"];
   if(/root.nine|nine.pair|twelve.exclusion|twelveseven|twelfth/.test(s))return[f+"/twelve-seven-ancestors","twelve-seven-ancestors"];
   if(/sixthirteennine|sixthirteenfour|six-thirteen/.test(s))return[f+"/six-thirteen-obstructions","six-thirteen-obstructions"];
   if(/cap|construction|low.fifth/.test(s))return[f+"/cap-and-construction-guards","cap-and-construction-guards"];
   if(/orbit.eleven|orbiteleven/.test(s))return[f+"/eleven-orbit-ancestors","eleven-orbit-ancestors"];
   return[f+"/first-growing-obstructions","first-growing-obstructions"];
  }
  if(/direct196|hosted1902|hostede446|fixed.five(?:[0-9]|.queue|.evidence)/.test(s)){
   if(/g42|g47/.test(s))return[d+"/eighth-coefficient-finite-frontiers","eighth-coefficient-finite-frontiers"];
   if(/g46|uniform.next|next.step|paired.repair/.test(s))return[d+"/eighth-coefficient-next-step","eighth-coefficient-next-step"];
   if(/trace|eighth/.test(s))return[d+"/eighth-boundary-trace","eighth-boundary-trace"];
   if(/actual1902|1902d4|four.eighteen|foureighteen/.test(s))return[d+"/four-eighteen-five-high-block","four-eighteen-five-high-block"];
   if(/local.witness|old.witness|live.parent/.test(s))return[d+"/local-physical-witnesses","local-physical-witnesses"];
   if(/four.nine|fournine/.test(s))return[d+"/uniform-four-nine-blocks","uniform-four-nine-blocks"];
   if(/five.parent|fiveparent|actual.g|actualg/.test(s))return[d+"/same-frame-five-parent-join","same-frame-five-parent-join"];
   if(/paired.nine|ninepair/.test(s))return[d+"/paired-nine-heads","paired-nine-heads"];
   if(/prefix|four.c0|clock/.test(s))return[d+"/prefix-clock-constraints","prefix-clock-constraints"];
   if(/root.zero|transport|fixed.five|queue/.test(s))return[d+"/fixed-five-entry-preparation","fixed-five-entry-preparation"];
   return[d+"/current-frame-continuation","current-frame-continuation"];
  }
  if(/494839|originalarithmeticguard|arithmetic.guard/.test(s)){
   if(/common.window|commonwindow|conditioned.actual|conditionedactual/.test(s))return[a+"/conditioned-common-windows","conditioned-common-windows"];
   if(/periodic.family|physical.periodicity|physicalperiodicity|periodicfamily/.test(s))return[a+"/physical-periodicity","physical-periodicity"];
   if(/stock.lineage|stocklineage|stock.mass|stockmass|stock.cycle|stockcycle/.test(s))return[a+"/stock-lineage-and-return","stock-lineage-and-return"];
   if(/two.anchor|twoanchor|run.output|runoutput|run.pairing|run.rewrite/.test(s))return[a+"/two-anchor-run-expansion","two-anchor-run-expansion"];
   if(/finite.predecessor|finitepredecessor/.test(s))return[a+"/finite-predecessor-coverage","finite-predecessor-coverage"];
   if(/profile.growth|profilegrowth/.test(s))return[a+"/actual-profile-growth","actual-profile-growth"];
   if(/maximal/.test(s))return[a+"/cofinal-maximal-profiles","cofinal-maximal-profiles"];
   if(/homogeneous/.test(s))return[a+"/homogeneous-interval-replacement","homogeneous-interval-replacement"];
   if(/bounded.stock|boundedstock/.test(s))return[a+"/bounded-stock-deletion","bounded-stock-deletion"];
   if(/scalar|all.label|alllabel/.test(s))return[a+"/scalar-stock-and-interval-replacement","scalar-stock-and-interval-replacement"];
   if(/even.head|evenhead/.test(s))return[a+"/even-head-one-continuation","even-head-one-continuation"];
   if(/actual.transfer|actualtransfer/.test(s))return[a+"/growing-collar-nine-transfer","growing-collar-nine-transfer"];
   if(/original.guard19/.test(s))return[a+"/scalar-stock-and-interval-replacement","scalar-stock-and-interval-replacement"];
   if(/original.guard18|stock.cut|stockcut|stock.pump|stockpump|return.obstruction|returnobstruction/.test(s))return[a+"/stock-cuts-and-pumps","stock-cuts-and-pumps"];
   if(/original.guard17|flat.head|flathead|nine.interior|nineinterior/.test(s))return[a+"/head-boundary-and-nine-interior","head-boundary-and-nine-interior"];
   if(/cofinal|acceptance.scope/.test(s))return[a+"/cofinal-qualification","cofinal-qualification"];
   if(/(?:^|\/)494839-(?:cp[0-9]+|(?:root-)?checkpoint[0-9]+|issue506-anchor)(?:\/|$)/.test(p.toLowerCase())||/physical.cp/.test(s))return["docs/history/infrastructure/physical-preservation/arithmetic-guards","arithmetic-guard-preservation"];
   return[a+"/source-and-provider-qualification","source-and-provider-qualification"];
  }
  throw Error("UNCLASSIFIED_ORIGINAL:"+p);
 }
 function choose(q){return q.original_paths.slice().sort((a,b)=>{
  const score=p=>(p.startsWith(".github/")?-1000:0)+(/\.lean(?:\.txt)?$/.test(p)&&!/\/(?:source|full|imported|audit)\.lean(?:\.txt)?$/i.test(p)?-400:0)+(/(?:SOURCE|PROOF_SOURCE)\.txt$/.test(p)?-100:0)+p.length/100;
  return score(a)-score(b)||a.localeCompare(b);
 })[0];}
 function labelOf(q,p){
  const b=p.split("/").pop(),proj=pm.get(q.tuple[2]),plain=b.replace(/\.(?:lean\.txt|tar\.gz|yml\.txt|jsonpart|[a-z0-9]+)$/i,"");
  if(/^(?:CP[0-9]+OwnedCommentBody|ISSUE506(?:_[0-9]+)?|ROOT_STATUS_PRIOR|ROOT_COORDINATION(?:_BEFORE_ACTIVATION)?|PROFILE_COORDINATION|CARRIER_COORDINATION|CARRIER_REUSE_COORDINATION)$/i.test(plain))return "coordination-record";
  if(/^CHECKPOINT$/i.test(plain))return "preservation-record";
  if(!/^(?:source|original-source|proof-source|source-original|original-proof-source|full|imported|audit|importedaudit|original-source|type-source|original-type-source|original-type-audit)$/i.test(plain.replace(/_/g,"-")))return plain;
  if(proj){const mods=proj.imports.flatMap(x=>x.names||[]).filter(x=>x.startsWith("P196."));
   const ns=proj.namespaces.filter(x=>x.kind==="namespace").map(x=>x.name).find(x=>x.split(".").length>2);
   const name=mods[0]?.split(".").slice(-1)[0]||ns?.split(".").slice(-1)[0];
   if(name)return name+(/type|audit|imported/i.test(b)||proj.declarations.length===0?"-type-audit":"-source");
  }
  return plain;
 }
 function filename(p,label,blob){
  let b=p.split("/").pop(),ext=(b.match(/\.(?:lean\.txt|tar\.gz|yml\.txt|jsonpart|[a-z0-9]+)$/i)||[""])[0].toLowerCase();
  let s=slug(label).replace(/^(?:research-|ffba-|2fda-|494839-)+/g,"").replace(/(?:^|-)root[0-9]+(?=-|$)/g,"-").replace(/(?:^|-)agent[0-9]+(?=-|$)/g,"-").replace(/checkpoint[0-9]+-?/g,"").replace(/(?:^|-)cp[0-9]+(?=-|$)/g,"-").replace(/(?:^|-)(?:native|original)(?:13[5-8])(?=-|$)/g,"-original").replace(/-+/g,"-").replace(/^-|-$/g,"");
  if(!s)s="historical-record";
  if(s.length>96)s=s.slice(0,96).replace(/-$/,"");
  return s+"--"+blob.slice(0,12)+ext;
 }
 const contents=[];
 for(const q of Q.tuples){
  const p=choose(q),proj=pm.get(q.tuple[2]),label=labelOf(q,p),[base,subject]=topic(p,label),k=kp.get(q.tuple[2]);
  let purpose,path,kind;
  if(selected[q.index]){
   const m=selected[q.index];if(!m.exact||JSON.stringify(m.actual_tuple)!==JSON.stringify(q.tuple))throw Error("ALIAS_TUPLE");
   path=m.path;purpose="existing-exact-content";kind="existing-alias";
  }else{
   kind="new-literal-content";
   const b=p.split("/").pop();
   if(p.startsWith(".github/")||/WORKFLOW|workflow\.yml/i.test(b)){purpose="workflow-history";path="docs/history/infrastructure/workflows/"+subject+"/"+filename(p,label,q.tuple[2]);}
   else{
    purpose=/\.olean$/.test(b)?"original-objects":/\.tar\.gz$/.test(b)?"source-replay-archives":proj?(/audit|type|imported/i.test(b)||proj.declarations.length===0?"audit-source":"source-history"):/\.md$/i.test(b)?"historical-notes":/\.(?:py|js)$/.test(b)?"control-source":/(?:MANIFEST|SELECTION|ACTIVATE|AUTHORITY|BINDING|INPUT|WORKFLOW)/i.test(b)||/\/controls?\//i.test(p)?"control-records":/\.(?:txt|log)$/.test(b)?"original-streams":"verification-records";
    path=base+"/"+purpose+"/"+filename(p,label,q.tuple[2]);
   }
   if(purpose==="verification-records"){
     if(/\/original\/records\/record-[0-9]+\.json$/.test(p))purpose="receipt-catalog/"+q.tuple[2][0];
     else if(/\/raw\/(?:restored_|prior_)/.test(p))purpose="provider-receipts";
     else if(/\/raw\/source_[0-9]+/.test(p))purpose="source-receipts";
     else if(/REVIEW|PEER|AUTHOR|CHECKS|CHECKER/i.test(b))purpose="review-records";
     else if(/ADMISSION|VALIDATION|STATUS|OUTCOME|SUMMARY/i.test(b))purpose="status-records";
     else if(/PUBLICATION|INDEX|MAP|CUSTODY|EXPORT/i.test(b))purpose="custody-records";
     else if(/RECEIPT|RESULT|COMPLETION/i.test(b))purpose="process-records";
     path=base+"/"+purpose+"/"+filename(p,label,q.tuple[2]);
    }
    const frozenPackage=p.match(/^research\/checkpoints\/(alternating-high-stock-splice|recurrent-mixed-loss|cross-age-contact)\/([^/]+)$/);
    if(frozenPackage){path="research/automata/closed-safe-dfa/splicing/reproduction/"+frozenPackage[1]+"/"+frozenPackage[2];purpose="coherent-original-reproduction-package";}
    if(fm.has(q.tuple[2])){path=fm.get(q.tuple[2]);purpose="control-records";}
  }
  if(path.startsWith(".github/")||path.startsWith("lean/")&&kind!=="existing-alias")throw Error("ACTIVE_PROMOTION");
  if(kind==="new-literal-content"&&/(?:^|\/|[-_])(?:root[0-9]+|agent[0-9]+)(?:\/|[-_.]|$)/i.test(path))throw Error("ACTOR_PATH");
  contents.push({query_index:q.index,tuple:q.tuple,path,subject,logical_subject_path:base,purpose,disposition:kind,chosen_original_path:p,version_indexes:q.version_indexes,source_projection:proj?proj.identity:null,...(k?{whole_authenticated_identity:k}:{}),qualification:"Original bytes and exact historical source/status scope are preserved. No changed-module compilation, private restore, native replay, or active workflow/registry admission is supplied."});
 }
 const pathMap=new Map();
 for(const c of contents){if(pathMap.has(c.path)&&JSON.stringify(pathMap.get(c.path))!==JSON.stringify(c.tuple))throw Error("DESTINATION_COLLISION");pathMap.set(c.path,c.tuple);}
 const versionQuery=new Map();for(const q of Q.tuples)for(const i of q.version_indexes){if(versionQuery.has(i))throw Error("DUPLICATE_VERSION_SELECTOR");versionQuery.set(i,q);}
 const vs=V.versions.map(v=>{const q=versionQuery.get(v.index);if(!q)throw Error("VERSION_COVERAGE");const c=contents[q.index];return{...v,query_index:q.index,current_path:c.path,disposition:c.disposition};});
 if(vs.length!==6319||contents.length!==4660||vs.some((v,i)=>v.index!==i))throw Error("FIXED_DOMAIN");
 return{schema:"p196.fixed99.subject-routing.v1",before:V.before,after:V.after,counts:{versions:vs.length,distinct_tuples:contents.length,existing_aliases:contents.filter(x=>x.disposition==="existing-alias").length,new_original_payloads:contents.filter(x=>x.disposition==="new-literal-content").length},contents,versions:vs,qualification:"All source, workflow, native-output and control bodies are historical evidence. Active canonical Lean, registries and workflows are unchanged. Original paths/commits/versions remain explicit and invertible."};
};
