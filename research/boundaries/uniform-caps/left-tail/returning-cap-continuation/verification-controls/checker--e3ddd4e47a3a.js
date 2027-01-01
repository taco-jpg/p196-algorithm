function checkCarryParityPacket(input, identity) {
 const checks=[];const ck=(topic,name,ok)=>{checks.push({topic,name,passed:!!ok});if(!ok)throw Error(topic+": "+name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const si=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 for(const m of input.modules){
  ck("sources",m.module+" source",si(identity(m.source_text),m.source));
  ck("sources",m.module+" imports",eq(m.source_text.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),m.imports));
  ck("sources",m.module+" audits",eq([...m.source_text.matchAll(/^#print axioms (.+)$/gm)].map(x=>"Agent107.FoldedTransducer.CarryParityFactor."+x[1]),m.audits));
  ck("trust",m.module+" no proof gaps",!/^\s*(axiom|constant)\s/m.test(m.source_text)&&!/(^|[^A-Za-z0-9_])(sorry|admit|native_decide)([^A-Za-z0-9_]|$)/.test(m.source_text));
 }
 const graph=new Map(input.complete_import_closure.map(x=>[x.module,x]));
 for(const m of input.modules.concat(input.full_project_owners)){
  ck("owners",m.module,si(identity(m.source_text),m.source));
  for(const imp of m.imports||[])if(imp.startsWith("P196."))ck("imports",m.module+" -> "+imp,graph.has(imp));
 }
 for(const[path,o]of Object.entries(input.full_standard_owners))ck("standard",path,si(identity(o.full_text),o.identity));
 for(const c of input.own_contracts)ck("own-contracts",c.name,input.modules.find(x=>x.module===c.module).source_text.includes(c.full_declaration)&&si(identity(c.full_declaration),c.identity));
 for(const c of input.project_contracts){const o=input.full_project_owners.find(x=>x.module===c.module);ck("project-contracts",c.module+"."+c.name,!!o&&o.source_text.includes(c.full_declaration)&&si(identity(c.full_declaration),c.identity));}
 for(const c of input.standard_contracts){const o=input.full_standard_owners[c.path];ck("standard-contracts",c.path+"."+c.name,!!o&&o.full_text.includes(c.full_declaration)&&si(identity(c.full_declaration),c.identity));}
 const t=input.computational_basis.full_factor.complete_table,q=t.quotient;
 const data=input.modules[0].source_text,sem=input.modules[1].source_text;
 const literal=(source,name)=>{const p=source.indexOf("def "+name+" "),start=source.indexOf(":=",p)+2;let depth=0,beg=-1,end=-1;for(let i=start;i<source.length;i++){if(source[i]==="["){if(beg<0)beg=i;depth++;}if(source[i]==="]"){depth--;if(depth===0){end=i+1;break;}}}if(p<0||beg<0||end<0)throw Error("List "+name);return source.slice(beg,end);};
 ck("tables","66 states",eq([...literal(sem,"summaryStates").matchAll(/\((\d+), (\d+)\)/g)].map(x=>[+x[1],+x[2]]),t.states));
 ck("tables","66 transitions",eq(JSON.parse(literal(sem,"summaryTransitions")),t.table));
 ck("tables","projection",eq(JSON.parse(literal(sem,"projectionTable")),q.projection));
 ck("tables","8 transitions",eq(JSON.parse(literal(data,"transitionTable")),q.table));
 ck("tables","8 finish",eq(JSON.parse(literal(data,"finishTable")),q.finish.map(r=>r.map(Boolean))));
 const decode=(n,c)=>{const a=c?Math.floor(n/4):n;return[a%2,Math.floor(a/2)%2];};
 const compose=(f,g,c)=>{const a=decode(f,c),b=decode(g,a[0]);return[b[0],a[1]^b[1]];};
 for(let c=0;c<2;c++)ck("identity","code4 carry"+c,eq(decode(4,c),[c,0]));
 for(let s=0;s<66;s++)for(let k=0;k<3;k++){
  const n=t.table[s][k],a=[0,12,15][k];ck("finite-transition","range"+s+","+k,n>=0&&n<66);
  for(let c=0;c<2;c++){
   ck("finite-transition","forward"+s+","+k+","+c,eq(decode(t.states[n][0],c),compose(t.states[s][0],a,c)));
   ck("finite-transition","reverse"+s+","+k+","+c,eq(decode(t.states[n][1],c),compose(a,t.states[s][1],c)));
  }
  ck("quotient","transition"+s+","+k,q.projection[n]===q.table[q.projection[s]][k]);
 }
 for(let s=0;s<66;s++)for(let c=0;c<11;c++){
  const a=decode(t.states[s][0],0);let p=a[1],carry=a[0];
  if(c){const x=2*(c-1),k=x<9?0:x===9?1:2,b=decode([0,12,15][k],carry);carry=b[0];p^=b[1];}
  const b=decode(t.states[s][1],carry);p^=b[1];const k=c===0?0:c<6?1:2;
  ck("finish","state"+s+" center-slot"+c,p===Number(q.finish[q.projection[s]][k]));
 }
 for(let a=0;a<=18;a++)for(let c=0;c<2;c++){const got=decode([0,12,15][a<9?0:a===9?1:2],c),v=Math.floor((a+c)/10);ck("original-carry","letter"+a+" incoming"+c,eq(got,[v,v]));}
 for(const n of ["observer_transform","summary_original_carry_count","observer_center_slot","observer_original_carry_count"])ck("scope","public "+n,sem.includes("theorem "+n));
 ck("scope","even center",sem.includes("n ≤ 18 ∧ n % 2 = 0"));
 ck("scope","genuine offset sum",sem.includes("wordSum (fun i => carry q (k + i + 1)) n % 2"));
 ck("scope","existing supplier",sem.includes("P196.OriginalForwardImage.ofFn_getD xs"));
 ck("scope","core tactics only",!/\bconvert\b/.test(sem));
 return{schema:"P196_CARRY_PARITY_AUTHOR_CHECKS_V1",status:"PASS_STATIC_AND_FINITE_COMPARISONS_NOT_LEAN",count:checks.length,failed:0,topics:[...new Set(checks.map(x=>x.topic))],checks};
}
