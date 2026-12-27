return function buildX6EarlierLayer(input){
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=w=>w.join(","),check=(id,p,detail)=>{checks.push({id,pass:!!p,...(detail===undefined?{}:{detail})});if(!p)throw Error(id);},checks=[];
 const handoff=JSON.parse(input.handoff_raw),port=new Function(handoff.input.inverse_program)();
 const groups=handoff.output.rows,roots=[...new Map(groups.flatMap(g=>g.remaining_after_both.map(w=>[key(w),w]))).values()];
 check("Exact assigned four nongrowing groups",groups.length===4&&groups.every(g=>g.W[0]===1&&g.actual_clocks.W_growing===false&&g.actual_clocks.X_growing===true));
 check("Exactly28 correlated paths and25 distinctX6",groups.reduce((a,g)=>a+g.remaining_after_both.length,0)===28&&roots.length===25);
 function inverseIterative(p){
  let no=[{word:[],low:0,back:0}];for(const v of p){const next=[];for(const s of no)for(let a=0;a<=18;a++)for(let z=0;z<=1;z++){const l=a+s.low,b=a+z;if(Math.floor(b/10)===s.back&&l%10+b%10===v)next.push({word:[...s.word,a],low:Math.floor(l/10),back:z});}no=next;}
  const ng=no.filter(s=>s.word[0]>0).map(s=>s.word);let gr=[];
  if(p.length&&p[0]>0&&p[0]<=10){const a=p[0]<=9?p[0]+9:9;let states=[{word:[a],previous:a,low:Math.floor(a/10),back:1}];for(const v of p.slice(1)){const next=[];for(const s of states)for(let a=0;a<=18;a++)for(let z=0;z<=1;z++){const l=a+s.low,b=s.previous+z;if(Math.floor(b/10)===s.back&&l%10+b%10===v)next.push({word:[...s.word,a],previous:a,low:Math.floor(l/10),back:z});}states=next;}gr=states.filter(s=>[0,1].some(z=>Math.floor((s.previous+z)/10)===s.back)).map(s=>s.word);}
  return [...ng,...gr];
 }
 function profiles(q,p,growing){
  const low=[0];for(const a of q)low.push(Math.floor((a+low.at(-1))/10));
  let states=[[growing?1:0]];for(let i=0;i<6;i++){const next=[];for(const b of states)for(let z=0;z<=1;z++){const lowDigit=(q[i]+low[i])%10;
   const reflectedDigit=growing?(i===0?1:(q[i-1]+b[i])%10):(q[i]+z)%10;
   if(Math.floor((q[i]+z)/10)===b[i]&&lowDigit+reflectedDigit===p[i])next.push([...b,z]);}states=next;}
  if(!states.length)throw Error("No exact profile "+key(q)+" -> "+key(p));
  return {growing,low_carry_0_through_6:low,back_carry_0_through_6:states};
 }
 const allY=new Map(),rows=roots.map((X,index)=>{const ys=port.prefixPredecessors(X),ind=inverseIterative(X);check("Independent complete immediate inverse "+index,same(ys,ind),{X,Y_count:ys.length});return{X,earlier:ys.map(Y=>{allY.set(key(Y),Y);check("Only leading5 NG or9 growing "+index+"/"+key(Y),Y[0]===5||Y[0]===9);return{Y,...profiles(Y,X,Y[0]===9)};})};});
 check("78 unique-root edges and70 distinctY",rows.reduce((a,r)=>a+r.earlier.length,0)===78&&allY.size===70);
 const cert=input.certificate,nodes=new Map(cert.nodes.map(n=>[key(n.word),n])),priorSix=new Set(handoff.output.six_rank_certificate.nodes.map(n=>key(n.word)));
 check("New certificate exact711 unique nodes and34 roots",cert.nodes.length===711&&nodes.size===711&&cert.roots.length===34);
 check("No prior219 rows recomputed or copied into new certificate",cert.nodes.every(n=>!priorSix.has(key(n.word))));
 let edges=0;for(let i=0;i<cert.nodes.length;i++){const n=cert.nodes[i],p=port.prefixPredecessors(n.word),ip=inverseIterative(n.word);check("Complete recursive/iterative rank row "+i,same(p,n.predecessors)&&same(p,ip),n);check("Closed strict rank decrease "+i,p.every(w=>nodes.has(key(w))&&nodes.get(key(w)).rank<n.rank));check("Exact height "+i,n.rank===(p.length?1+Math.max(...p.map(w=>nodes.get(key(w)).rank)):0));check("Genuine width6 conflict "+i,n.word.length===6&&n.word.every(x=>Number.isInteger(x)&&0<=x&&x<=18)&&(n.word[0]!==n.word[5]||n.word[1]!==n.word[4]||n.word[2]!==n.word[3]));edges+=p.length;}
 check("746 edges and maximum11",edges===746&&Math.max(...cert.nodes.map(n=>n.rank))===11);
 const cut=new Map(cert.roots.map(r=>[key(r.word),r.rank]));check("Every cut root is one of the exact70Y",cert.roots.every(r=>allY.has(key(r.word))&&nodes.get(key(r.word))?.rank===r.rank));
 const visited=new Set();function visit(w){const k=key(w);if(visited.has(k))return;visited.add(k);for(const p of nodes.get(k).predecessors)visit(p);}for(const r of cert.roots)visit(r.word);check("No unrelated certificate nodes",visited.size===nodes.size);
 const annotated=rows.map(r=>({...r,earlier:r.earlier.map(e=>({...e,finite_rank:cut.get(key(e.Y))??null})),remaining_after_rank11:r.earlier.filter(e=>!cut.has(key(e.Y))).map(e=>e.Y)}));
 check("No X eliminated",annotated.every(r=>r.remaining_after_rank11.length>0));
 const pathRows=groups.flatMap((g,group_index)=>g.remaining_after_both.map(X=>{const x=g.complete_X_predecessors.find(p=>same(p.word,X));check("Original exactXcarry profile preserved "+group_index+"/"+key(X),!!x);return{group_index,M:g.M,S:g.S,V:g.V,W:g.W,X,original_X_profile:x,actual_clocks:g.actual_clocks,earlier:annotated.find(r=>same(r.X,X)).earlier};}));
 const residual=[...allY.values()].filter(Y=>!cut.has(key(Y)));
 check("36 residual words,21 NG and15 growing",residual.length===36&&residual.filter(Y=>Y[0]===5).length===21&&residual.filter(Y=>Y[0]===9).length===15);
 const boundary=input.exploration_boundary;
 for(let i=1;i<boundary.back.length;i++)check("Boundary path actual inverse edge "+i,port.prefixPredecessors(boundary.back[i]).some(w=>same(w,boundary.back[i-1])));
 check("Compatible short word honestly disclosed",same(boundary.back[0],[9,13,0,0,13,9])&&boundary.trace[1].matches===false);
 return{schema:"p196-four-nongrowing-surviving-x-earlier-layer-v1",status:"DATA_COMPLETE_NEW_FINITE_CERTIFICATE_SOURCE_ONLY_NOT_NATIVE_OR_ACTUAL_ADMISSION",scope:{X_paths:28,X_words:25,immediate_edges:78,Y_words:70,correlated_group_edges:pathRows.reduce((a,r)=>a+r.earlier.length,0),new_rank_roots:34,new_rank_nodes:711,new_rank_edges:746,maximum_rank:11,remaining_Y_words:36,remaining_Y_nongrowing:21,remaining_Y_growing:15,whole_X_eliminated:0},prior_handoff:input.handoff_pin,rows:annotated,correlated_paths:pathRows,new_rank_certificate:cert,remaining_Y_words:residual,
 time_scope:{generic_condition:"Canonical Y at time s, width>=6, and s>=12 excludes the34 rank<=11 prefixes once the adapted numeric rank theorem is formally checked.",actual_context:input.actual_time_context,actual_Y_lower_bound:14,source_of_actual_bound:"Root supplied t>=27 and Y time=t-13; not re-proved in this DATA artifact."},
 exploration:{processed_six_nodes:52249,open_six_frontier:22972,processed_five_nodes:30000,open_five_frontier:11380,cutoff_conclusions_used:false,first_width6_compatible:boundary.back[0],abstract_inverse_path:boundary.back,full_short_word_first_transition:boundary.trace[1],realized_history_claim:false},
 qualifications:["The existing219-six/242-five certificates are bound as prior DATA; their old closure producer is never executed.","Every new711 certificate row has its complete incoming list and a strict rank decrease. No truncated search frontier participates in this certificate.","The deeper bounded exploration proves neither root viability nor uniform exclusion. The compatible width6 node is not automatically a real trajectory along the chosen inverse edges.","All28 correlated M/S/V/W/X paths, both F5 values, and unassigned M-back6 are retained. The separate W=[9,6,5,18,4,4] branch is outside this scope.","No host, native, original provider, controller, ref, or admission action. Fixed15 closure is unchanged."],
 checks,passed:checks.filter(c=>c.pass).length,failed:0,findings_count:15,findings:15};};