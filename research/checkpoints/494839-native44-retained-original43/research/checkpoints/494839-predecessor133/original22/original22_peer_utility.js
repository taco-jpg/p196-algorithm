function reviewOriginal22SavedGraph(I,H) {
 const D=I.data,S=I.suffix,checks=[],records=[],J=JSON.stringify,K=q=>q.join(",");
 const eq=(a,b)=>J(a)===J(b),nums=a=>[...new Set(a)].sort((x,y)=>x-y);
 const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 const uniq=a=>[...new Map(a.map(q=>[K(q),q])).values()].sort(cmp);
 const check=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const same=(name,a,b)=>check(name,eq(a,b),{actual:H.pin(J(a)),expected:H.pin(J(b))});
 const model=I.modelSource.slice(0,I.modelSource.indexOf("\n\nfunction z5Forward"));
 const priorModel=I.suffixProgram.slice(I.suffixProgram.indexOf("function makePrefixModel"),I.suffixProgram.indexOf("\nconst TERMINAL_DOMAINS"));
 same("unchanged complete retained model",model,priorModel);
 same("model function pin",H.pin(model),I.suffixBoundary.retained_model_function);
 const leftRows=JSON.parse(model.match(/const rows=(\[\[.*?\]\]);/s)[1]);
 const domains=JSON.parse(I.suffixProgram.match(/const TERMINAL_DOMAINS=(\{.*?\});/s)[1]);
 const pairs=JSON.parse(I.suffixProgram.match(/const PAIR_DOMAIN=(\[\[.*?\]\]);/s)[1]);
 const leanPairs=[...I.pairSource.match(/def pairDomain[\s\S]*?:=\s*([\s\S]*?)\n\n/)[1].matchAll(/\((\d+),\s*(\d+)\)/g)].map(m=>[+m[1],+m[2]]);
 same("accepted actual pairDomain",pairs,leanPairs);
 for(let s=45;s<=53;s++){
  const m=I.terminalSource.match(new RegExp("\\| "+s+" => (\\[\\[.*?\\]\\])"));
  check("terminal literal exists "+s,!!m);if(m)same("terminal literal exact "+s,domains[s],JSON.parse(m[1]));
 }
 const head=s=>({25:[6,8],26:[12,17],27:[9,14],45:[4,9]}[s%80]||[leftRows[s%8][Math.floor((s+3)/4)%20]]);
 function audit(name,ss,lo,hi,width){
  same(name+" phases",ss.map(x=>x.phase),Array.from({length:hi-lo+1},(_,i)=>lo+i));
  for(let z=0;z<ss.length;z++){
   const st=ss[z],q=st.states,e=st.edges,prev=z?ss[z-1].states:null;if(z&&(st.phase-1)%4===0)width--;
   check(name+" widths "+st.phase,q.every(a=>Array.isArray(a)&&a.length===width),{width,rows:q.length});
   check(name+" coefficient bounds "+st.phase,q.every(a=>a.every(x=>Number.isSafeInteger(x)&&x>=0&&x<=18)));
   check(name+" unique sorted rows "+st.phase,eq(q,uniq(q)));
   check(name+" head guard "+st.phase,q.every(a=>head(st.phase).includes(a[0])));
   check(name+" edge coordinates "+st.phase,e.every(a=>a.length===3&&a.every(Number.isSafeInteger)&&prev&&a[0]>=0&&a[0]<prev.length&&(a[1]===0||a[1]===1)&&a[2]>=0&&a[2]<q.length));
   check(name+" unique edges "+st.phase,new Set(e.map(K)).size===e.length);
   check(name+" one target per source/carry "+st.phase,new Set(e.map(a=>a[0]+","+a[1])).size===e.length);
   check(name+" complete incoming coverage "+st.phase,z===0||new Set(e.map(a=>a[2])).size===q.length);
   check(name+" seed has no incoming edges "+st.phase,z!==0||e.length===0);
   if(st.original_indices){check(name+" original index bijection "+st.phase,st.original_indices.length===q.length&&eq(st.original_indices,nums(st.original_indices)));}
   records.push({graph:name,phase:st.phase,width,rows:q.length,edges:e.length,rows_pin:H.pin(J(q)),edges_pin:H.pin(J(e)),...(st.original_indices?{original_indices:st.original_indices}:{})});
  }
 }
 const vp=[[5,1],[6,0],[9,1],[10,0],[10,1],[11,0],[14,1],[15,0],[15,1]],parameters=[];
 for(const[V,C]of vp)for(let x=0;x<=18;x++)parameters.push({V,K:C,x,row:[18,11,6,13,16,15,9,7,5+Math.floor((V+C)/10),(V+1)%10+(V+C)%10,x]});
 same("nine source pairs",D.pairs,vp);same("complete ordered 171 labels",D.parameters,parameters);
 check("171 distinct label images",new Set(parameters.map(p=>K(p.row))).size===171);
 same("exact sorted seed image",D.early_stages[0].states,uniq(parameters.map(p=>p.row)));
 audit("early",D.early_stages,22,36,11);
 check("full phase27 guard",D.early_stages.find(s=>s.phase===27).states.every(q=>eq(q.slice(0,7),[14,13,6,4,6,5,2])));
 check("explicit phase36 fifth13",D.early_stages.at(-1).states.every(q=>q[4]===13));
 const old=new Map(S.stages.map(s=>[s.phase,s]));
 audit("saved suffix",S.stages.filter(s=>s.phase<=53),36,53,8);
 for(let s=45;s<=53;s++){
  const n=s<=48?4:s<=52?3:2,a=new Set(domains[s].map(K));
  check("saved actual terminal guard "+s,old.get(s).states.every(q=>q.length>=n&&a.has(K(q.slice(0,n)))));
 }
 check("saved phase53 width3",old.get(53).states.every(q=>q.length===3));
 check("saved actual pair second/third",old.get(53).states.every(q=>new Set(pairs.map(K)).has(K(q.slice(1,3)))));
 const ix36=new Map(old.get(36).states.map((q,i)=>[K(q),i])),map36=D.early_stages.at(-1).states.map(q=>ix36.get(K(q)));
 check("all345 phase36 rows in1254 universe",map36.length===345&&map36.every(Number.isSafeInteger));
 same("exact phase36 map",D.at36_mapping_to_saved,map36);check("phase36 map injective",new Set(map36).size===map36.length);

 function filterSaved(start,end,initial,guard){
  let ids=nums(initial);const out=[{phase:start,states:ids.map(i=>old.get(start).states[i]),original_indices:ids,edges:[]}];
  for(let phase=start+1;phase<=end;phase++){
   const src=new Map(out.at(-1).original_indices.map((x,i)=>[x,i])),retained=[];
   for(const e of old.get(phase).edges)if(src.has(e[0])&&guard(phase,old.get(phase).states[e[2]]))retained.push(e);
   ids=nums(retained.map(e=>e[2]));const dst=new Map(ids.map((x,i)=>[x,i]));
   out.push({phase,states:ids.map(i=>old.get(phase).states[i]),original_indices:ids,edges:retained.map(([a,c,b])=>[src.get(a),c,dst.get(b)])});
  }return out;
 }
 const common=filterSaved(36,45,map36,(s,q)=>s!==45||!eq(q.slice(0,4),[4,5,10,9]));
 same("complete common filter/remap",D.common_stages,common);audit("common",D.common_stages,36,45,8);
 const a=[],b=[],last=common.at(-1);
 for(let i=0;i<last.states.length;i++)(eq(last.states[i].slice(0,4),[4,5,12,14])?a:b).push(last.original_indices[i]);
 check("phase45 origins disjoint",a.every(i=>!new Set(b).has(i)));same("phase45 origins complete",nums([...a,...b]),last.original_indices);
 const guardA=(s,q)=>(s!==49||eq(q.slice(0,3),[10,8,8])||eq(q.slice(0,3),[10,8,9]))&&(s!==53||q[2]!==6);
 const A=filterSaved(45,53,a,guardA),B=filterSaved(45,53,b,()=>true);
 same("complete A filter/remap",D.twelve_fourteen_branch,A);same("complete B filter/remap",D.other45_branch,B);
 audit("A",D.twelve_fourteen_branch,45,53,5);audit("B",D.other45_branch,45,53,5);
 same("A exact original45 identities",A[0].original_indices,nums(a));same("B exact original45 identities",B[0].original_indices,nums(b));
 check("A phase49 conditional guard",A.find(s=>s.phase===49).states.every(q=>guardA(49,q)));
 check("A phase53 excludes6",A.at(-1).states.every(q=>q[2]!==6));
 check("B phase53 preserves6 when edges allow",B.at(-1).states.some(q=>q[2]===6));
 function back(ss,terminal){
  let alive=nums(terminal===undefined?ss.at(-1).states.map((_,i)=>i):terminal),out=[{phase:ss.at(-1).phase,indices:alive}];
  for(let k=ss.length-1;k>0;k--){const a=new Set(alive),prev=[];for(const e of ss[k].edges)if(a.has(e[2]))prev.push(e[0]);alive=nums(prev);out.push({phase:ss[k-1].phase,indices:alive});}return out.reverse();
 }
 const backA=back(A),backB=back(B),allowed45=new Set([...backA[0].indices.map(i=>A[0].original_indices[i]),...backB[0].indices.map(i=>B[0].original_indices[i])]);
 const backCommon=back(common,last.original_indices.map((v,i)=>allowed45.has(v)?i:-1).filter(i=>i>=0));
 const allowed36=new Set(backCommon[0].indices.map(i=>common[0].original_indices[i]));
 const backEarly=back(D.early_stages,map36.map((v,i)=>allowed36.has(v)?i:-1).filter(i=>i>=0));
 same("A full backward preimages",D.backward.twelve_fourteen,backA);same("B full backward preimages",D.backward.other45,backB);
 same("common full backward preimages",D.backward.common,backCommon);same("early full backward preimages",D.backward.early,backEarly);
 const aliveKeys=new Set(backEarly[0].indices.map(i=>K(D.early_stages[0].states[i]))),surviving=parameters.filter(p=>aliveKeys.has(K(p.row)));
 same("exact79 surviving labels",D.surviving_parameters,surviving);same("exact9 surviving pairs",D.surviving_pairs,uniq(surviving.map(p=>[p.V,p.K])));
 const counts={parameters:parameters.length,new_model_calls:2*D.early_stages.slice(0,-1).reduce((a,s)=>a+s.states.length,0),new_model_phases:[22,35],saved_edge_reuse_phases:[36,52],early_rows:D.early_stages.reduce((a,s)=>a+s.states.length,0),early_edges:D.early_stages.reduce((a,s)=>a+s.edges.length,0),common_rows:common.reduce((a,s)=>a+s.states.length,0),common_edges:common.reduce((a,s)=>a+s.edges.length,0),twelve_fourteen_terminal53:A.at(-1).states.length,other_terminal53:B.at(-1).states.length,surviving_parameters:surviving.length,surviving_pairs:uniq(surviving.map(p=>[p.V,p.K])).length};
 same("all data counters",D.counts,counts);same("all execution counters",I.execution.counts,counts);
 same("execution program identity",I.execution.program,I.pins.program);same("execution boundary identity",I.execution.boundary,I.pins.boundary);same("execution data identity",I.execution.data,I.pins.data);
 same("old execution source identity",I.suffixExecution.program,I.pins.suffixProgram);same("old execution data identity",I.suffixExecution.result,I.pins.suffix);
 same("frozen suffix identity",I.boundary.saved_suffix,I.pins.suffix);
 check("reported one original invocation",I.execution.invocations===1);
 check("computational status",D.status==="COMPUTATIONAL_EVIDENCE_NOT_LEAN"&&I.execution.status==="COMPUTATIONAL_EVIDENCE_NOT_LEAN"&&D.Lean_invocations===0&&I.execution.Lean_invocations===0);
 check("no fifth15 premise",D.no_phase36_fifteen_premise===true);check("conditional45 origin flag",D.conditional45_origin_preserved===true);
 const projection=vp.map(([V,C])=>({V,K:C,surviving_x:surviving.filter(p=>p.V===V&&p.K===C).map(p=>p.x),rejected_x:parameters.filter(p=>p.V===V&&p.K===C&&!aliveKeys.has(K(p.row))).map(p=>p.x)}));
 return{schema:"p196-original22-one-coefficient-independent-data-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",input_pins:I.pins,checks,check_count:checks.length,failed_checks:checks.filter(c=>!c.pass),counts,stage_records:records,independent_backward:{early:backEarly,common:backCommon,twelve_fourteen:backA,other45:backB},phase36_mapping:map36,phase45_origins:{twelve_fourteen:a,other:b},surviving_parameters:surviving,label_projection:projection,scope_limitations:["Retained early model outputs are original computational evidence. This reviewer did not call next/raw/norm or prove transition equations.","Saved suffix use ends at53. Later54..61 edges and old surviving-seed pruning are not used.","Original14 plus actual fifth36=13 and reviewed source-only parameter supplier remain explicit.","This utility only filters retained edges and validates indices/lists. No transition, Lean, host or artifact execution."]};
}