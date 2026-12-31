function review(I){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const s=I.source.body,a=I.audit.body,P=I.plan;
 ck('two public statements',(s.match(/^theorem /gm)||[]).length===2);
 ck('no proof holes/custom axioms',!/\b(sorry|admit|axiom|native_decide)\b/.test(s));
 ck('literal124 accepted providers',JSON.stringify(P.providers)===JSON.stringify(I.original_providers)&&Object.keys(P.providers).length===124);
 const pos=new Map(P.topological_order.map((x,i)=>[x,i]));ck('125 unique nodes',pos.size===125&&P.topological_order.length===125);
 ck('closed topological graph',Object.entries(P.graph).every(([m,ps])=>ps.every(p=>pos.has(p)&&pos.get(p)<pos.get(m))));
 ck('exact direct imports',s.split('\n').filter(x=>x.startsWith('import ')).map(x=>x.slice(7)).join('|')===P.target.imports.join('|'));
 for(const ep of P.target.theorem_endpoints){ck(ep.name+'.source_type',s.includes('theorem '+ep.name.split('.').at(-1)+ep.raw_type+' := by'));ck(ep.name+'.audit_type',a.includes('example'+ep.raw_type+' :=\n  '+ep.name+' t n d can head'));}
 const carry=(x,b)=>Math.floor((x+b)/10),digit=(x,b)=>(x+b)%10,cases=[[15,0,0,7,1,0],[2,0,1,11,0,1],[14,1,0,6,1,0]],cells=[];
 for(const [y,lo,hi,x,z,next] of cases){const found=[];for(let v=0;v<19;v++)for(let b=0;b<2;b++)if(carry(v,b)===hi&&y===digit(v,lo)+digit(v,b))found.push([v,b,carry(v,lo)]);cells.push({y,lo,hi,found});ck('exact NG cell '+[y,lo,hi],JSON.stringify(found)===JSON.stringify([[x,z,next]]));}
 const terminal=[];for(let v=0;v<19;v++)for(let b=0;b<2;b++)if(carry(v,b)===1&&18===digit(v,0)+digit(v,b))terminal.push([v,b]);ck('empty18 low0 high1 cell',terminal.length===0);
 ck('no external width/time premise',P.target.theorem_endpoints.every(e=>JSON.stringify(e.callers)===JSON.stringify(['t','n','d','can','head'])));
 return {schema:'p196.root117.15214-author-checks.v1',status:checks.every(x=>x.pass)?'SOURCE_CHECKS_PASSED_NATIVE_PENDING':'FINDING',checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,cells,terminal,native_actions:0,claim:'Source and finite scalar checks, not Lean acceptance.'};
}
