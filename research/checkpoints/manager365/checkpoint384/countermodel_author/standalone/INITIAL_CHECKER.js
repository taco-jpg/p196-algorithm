function check(I,H,P) {
 const checks=[],add=(name,ok)=>checks.push({name,pass:!!ok});
 const eq=(n,a,b)=>add(n,JSON.stringify(a)===JSON.stringify(b));
 const api=JSON.parse(I.API), C=JSON.parse(I.CONTRACTS), M=JSON.parse(I.MODEL_DATA);
 const inv=JSON.parse(I.INVERSE), diag=JSON.parse(I.MOD11), manifest=JSON.parse(I.INPUTS);
 for(const e of manifest.entries){add("present:"+e.label,typeof I[e.label]==="string");if(typeof I[e.label]==="string")eq("identity:"+e.label,H.ident(I[e.label]),e.identity);}
 for(const [label,key]of [["SOURCE","source"],["PUBLIC","public"],["FULL","full"],["GENERATOR","generator"],["CONTRACTS","used_contracts"]])eq("API:"+key,H.ident(I[label]),api[key]);
 eq("contract-source",C.source,api.source);
 const overrides={"carry":{"header":"def carry (q : Nat → Nat) : Nat → Nat","type":"Nat → Nat","body":"| 0 => 0\n  | i + 1 => (q i + carry q i) / 10"},"value":{"header":"def value (d : Nat → Nat) : Nat → Nat","type":"Nat → Nat","body":"| 0 => 0\n  | L + 1 => value d L + d L * 10 ^ L"},"reverseFuel":{"header":"def reverseFuel : Nat → Nat → Nat → Nat","type":"Nat → Nat → Nat → Nat","body":"| 0, _, acc => acc\n  | fuel + 1, n, acc =>\n      if n = 0 then acc else reverseFuel fuel (n / 10) (10 * acc + n % 10)"},"orbit":{"header":"def orbit (n : Nat) : Nat → Nat","type":"Nat → Nat","body":"| 0 => n\n  | k + 1 => step (orbit n k)"}},boundary=[];
 function exactDecl(s,n,id){
 let d=P.apiDecl(s,n,id);
 const hit=d.declaration.search(/\n(?:private\s+)?instance\b/);
 if(hit>=0){
   const old=d.declaration; d.declaration=d.declaration.slice(0,hit).trimEnd();
   d.body=d.declaration.slice(d.header.length).replace(/^\s*:=\s*/,"");
   boundary.push({owner:id.git_blob,name:n,kind:"following-instance-excluded",removed:old.slice(d.declaration.length)});
 }
 if(n==="digitSum"){
   const cut=d.body.indexOf("\ntermination_by");
   if(cut<0)throw Error("digitSum equation boundary absent");
   d.body=d.body.slice(0,cut);
   d.boundary={kind:"well-founded-definition",equationExpressionOnly:true,terminationCommandsRemainInDeclaration:true};
 }
 if(overrides[n]){
   Object.assign(d,overrides[n]);
   d.boundary={kind:"recursive-equations",headerExcludesEquationRows:true};
 }
 return d;
}
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"];
 for(const d of api.own){const e=P.apiDecl(I.SOURCE,d.name,H.ident(I.SOURCE));for(const k of fields)eq("own:"+d.name+":"+k,d[k],e[k]);}
 const owners=new Map();
 for(const [k,v]of Object.entries(C.owners)){eq("owner:"+k,H.ident(I["OWNER_"+k]),v.identity);owners.set(v.identity.git_blob,I["OWNER_"+k]);}
 for(const d of C.records){const s=owners.get(d.owner.git_blob),e=exactDecl(s,d.name,H.ident(s));for(const k of fields)eq("used:"+d.qualified+":"+k,d[k],e[k]);eq("boundary:"+d.name,d.boundary,e.boundary);add("no-instance-spill:"+d.name,!/\n(?:private\s+)?instance\b/.test(d.declaration));}
 eq("own-count",api.own.length,27);eq("used-count",C.records.length,54);eq("owner-count",owners.size,12);
 eq("definition-count",api.own.filter(d=>d.kind==="def").length,8);
 eq("direct-imports",I.SOURCE.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)),api.directImports);
 for(const label of ["SOURCE","PUBLIC","FULL"]){
  const s=I[label],masked=P.scanLean(s);
  add(label+":autoImplicit",/^set_option autoImplicit false$/m.test(s));add(label+":async",/^set_option Elab.async false$/m.test(s));
  add(label+":no-open-open",!/^open\s+open\b/m.test(s));add(label+":no-placeholder",!/(?<![A-Za-z0-9_])(?:native_decide|sorry|admit|axiom|by_contra)(?![A-Za-z0-9_])/.test(masked));
  const lines=s.split("\n"),first=lines.findIndex(l=>l.trim()&&!l.startsWith("import "));add(label+":imports-leading",lines.every((l,i)=>!l.startsWith("import ")||i<first));
  const stack=[];let valid=true;for(const l of lines){if(/^namespace /.test(l))stack.push(l.slice(10).trim());else if(/^end /.test(l)&&stack.pop()!==l.slice(4).trim())valid=false;}add(label+":namespace-end",valid&&!stack.length);
 }
 const gen=Function(I.GENERATOR+";return generate;")(),G=gen({OWN:api.own,USED:C.records,OWNERS:C.owners,MODULE:api.module,SOURCE:api.source},H,P);
 eq("public-regenerate",G.publicAudit,I.PUBLIC);eq("full-regenerate",G.fullAudit,I.FULL);
 for(const [label,ds,count,args,bodies]of [["PUBLIC",api.own,27,35,8],["FULL",[...C.records,...api.own],81,231,45]]){
  const bs=P.assertionBlocks(I[label]);eq(label+":assertions",bs.length,count);
  eq(label+":arguments",bs.reduce((a,b)=>{const h=b.slice(0,b.indexOf(":="));return a+P.binderArgs(h.slice(7,P.topColon(h))).length},0),args);
  eq(label+":queries",I[label].split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14)),ds.map(d=>d.qualified));
  const terminal=bs.filter(b=>/\bexact (?:Iff\.)?rfl\s*$/.test(b)).length;
  const recursive=bs.filter(b=>/\bconstructor\b/.test(b)).length,well=bs.filter(b=>/rw \[DecimalMass\.digitSum\]/.test(b)).length,ctor=bs.filter(b=>/exact ⟨width, columns, carry_bounds, digits⟩/.test(b)).length;
  eq(label+":complete-bodies",terminal+recursive+well+ctor,bodies);eq(label+":terminal-rfl",terminal,label==="PUBLIC"?8:39);
  add(label+":no-null",!I[label].includes("(null)"));add(label+":no-instance-inside-assertion",!bs.some(b=>/\n(?:private\s+)?instance\b/.test(b)));
 }
 for(const d of api.own.slice(0,23))eq("old-literal:"+d.name,P.apiDecl(I.FIRST_SOURCE,d.name,{}).declaration,d.declaration);
 eq("source-inverse",I.SOURCE.replace(inv.sourceExtension.exactInsertion,""),I.FIRST_SOURCE);
 for(const [l,k]of [["FIRST_SOURCE","source"],["FIRST_PUBLIC","public"],["FIRST_FULL","full"],["FIRST_API","api"],["FIRST_CONTRACTS","contracts"],["FIRST_GENERATOR","generator"]])eq("first-artifact:"+l,H.ident(I[l]),inv.firstArtifacts[k]);
 eq("generator-comment-inverse",I.GENERATOR.replace("54 explicitly retained","51 explicitly retained"),I.FIRST_GENERATOR);

 const rows=M.rows,F=BigInt(M.construction.factor),phase=[7,5,1,2,4,8];
 eq("factor",F.toString(),(1n+10n**11n+10n**22n+10n**33n).toString());eq("factor-mod11",(F%11n).toString(),"0");eq("rows",rows.length,9);
 const values=api.own.find(d=>d.name==="exampleValue").body.match(/\| [0-8] => (\d+)/g).map(x=>x.match(/=> (\d+)/)[1]);eq("source-values",values,rows.map(r=>r.n));
 for(const r of rows){
  const j=r.i,N=BigInt(r.n),rev=BigInt(r.n.split("").reverse().join("")),d=r.n.split("").reverse().map(Number),L=d.length,q=d.map((x,k)=>x+d[L-1-k]),c=[0];
  for(let k=0;k<L;k++)c.push(Math.floor((q[k]+c[k])/10));
  eq("lift:"+j,N.toString(),(BigInt(M.construction.baseSteps[j])*F).toString());eq("reverse:"+j,rev.toString(),r.reverse);eq("width:"+j,L,r.width);eq("digits:"+j,d,r.digits_le);eq("columns:"+j,q,r.column_sum);eq("carry:"+j,c,r.carries);
  eq("canonical-value:"+j,d.reduce((s,x,k)=>s+BigInt(x)*10n**BigInt(k),0n).toString(),r.n);add("canonical-digits:"+j,d.every(x=>0<=x&&x<=9)&&d[L-1]>0);
  add("admissible:"+j,q[0]>0&&q.every((x,k)=>x<=18&&x===q[L-1-k]));add("true-center:"+j,q.every((x,k)=>k!==L-1-k||x%2===0));
  eq("mass:"+j,d.reduce((s,x)=>s+x,0),r.mass);eq("phase:"+j,r.mass%9,phase[(111+j)%6]);add("unit-mass:"+j,r.mass%3!==0);add("width-bounds:"+j,111+j+11<=4*L&&2*L<=111+j+7);
  eq("first-hit:"+j,N===rev,j===8);
  const Q=q.reduce((s,x,k)=>s+BigInt(x)*10n**BigInt(k),0n);eq("full-coefficient-value:"+j,Q.toString(),(N+rev).toString());eq("integer-mod11:"+j,(N%11n).toString(),"0");eq("coefficient-mod11:"+j,(Q%11n).toString(),"0");eq("diagnostic-value:"+j,Q.toString(),diag.exactRows[j].fullCoefficientValue);
  if(j<8){eq("step:"+j,(N+rev).toString(),rows[j+1].n);const out=q.map((x,k)=>(x+c[k])%10);if(c[L])out.push(c[L]);eq("true-digits-map:"+j,out,rows[j+1].digits_le);eq("true-columns-map:"+j,out.map((x,k)=>x+out[out.length-1-k]),rows[j+1].column_sum);add("all-carry-bounds:"+j,c.every(x=>x<=1));}
 }
 eq("width-sequence",rows.map(r=>r.width),[42,42,42,43,43,43,44,44,44]);
 eq("prefix-chain",rows.slice(0,6).map(r=>r.column_sum.slice(0,3)),[[3,0,9],[6,0,18],[12,1,17],[3,4,9],[6,9,9],[13,9,9]]);
 const v=rows[0],w=rows[1],q=rows[2],h=rows[3],p=rows[4],g=rows[5],r=rows[6],z=rows[7];
 eq("ThreeZeroNinePorts",[v.width,w.width,v.carries[0],v.carries[v.width],v.column_sum[0],v.carries[1],v.carries[v.width-1],v.column_sum[1],v.carries[2],v.carries[v.width-2],v.column_sum[2],v.carries[3],v.carries[v.width-3]],[42,42,0,0,3,0,0,0,0,0,9,0,0]);
 eq("SixZeroEighteenPorts",[w.width,q.width,w.carries[0],w.carries[w.width],w.column_sum[0],w.carries[1],w.carries[w.width-1],w.column_sum[1],w.carries[2],w.carries[w.width-2],w.column_sum[2],w.carries[3],w.carries[w.width-3]],[42,42,0,0,6,0,0,0,0,1,18,1,1]);
 eq("Surviving349",[h.width,q.width+1,q.carries[0],q.carries[q.width],q.column_sum[0],q.carries[1],q.column_sum[1],q.carries[2],q.carries[q.width-1],q.column_sum[2],q.carries[3],q.carries[q.width-2]],[43,43,0,1,12,1,1,0,0,17,1,1]);add("surviving-free-bit",q.carries[q.width-3]<=1);
 for(const [label,row,expect]of [["six-digits",w,[3,0,9,3,0,9]],["twelve-digits",q,[6,0,8,6,1,9]],["output349-digits",h,[2,2,7,1,2,2]]])eq(label,[row.digits_le[0],row.digits_le[1],row.digits_le[2],row.digits_le[row.width-1],row.digits_le[row.width-2],row.digits_le[row.width-3]],expect);
 eq("growth-clock",[g.carries[43],r.carries[44],z.carries[44]],[1,0,0]);
 for(let k=0;k<44;k++){const image=(r.column_sum[k]+r.carries[k])%10+(r.column_sum[k]+r.carries[43-k])%10;eq("whole-guard-equation:"+k,image,z.column_sum[k]);add("whole-guard-low:"+k,image<=9);}
 eq("projection-bits",[h.carries[40],p.carries[40],g.carries[40],r.carries[41]],[1,1,0,1]);eq("selector",[g.column_sum[3],g.carries[40]],[2,0]);eq("lower-images",[r.column_sum[3],z.column_sum[3],r.carries[4],r.carries[40]],[12,4,1,0]);eq("initial-outer-digits",[v.digits_le[41],v.digits_le[0]],[3,0]);
 const exploration=JSON.parse(I.EXPLORER_RESULT),scope=JSON.parse(I.EXPLORER_SCOPE);
 eq("search-bound",exploration.tested,11050);eq("scope-bound",scope.bounds.canonical_column_words,11050);eq("unit-complements",exploration.unit_complement_count,169);eq("lower-unit",exploration.modes.lower_low.unit,125);eq("upper-unit",exploration.modes.upper.unit,44);eq("no-new-enumeration",M.execution.newEnumerationAfterBoundedTest,0);
 const proof=api.own.find(d=>d.name==="example_initial_not_canonical_image").body;
 for(const a of ["canonical_step_digits","hm.digits","columnSum_bounded d 42","hm.carry_bounds 41","columnSum_symmetric d 42 41","carry (columnSum d 42) 0 = 0","extended (columnSum d 41) 41 41 = 1","exampleDigits 0 41 = 3"])add("image-proof:"+a,proof.includes(a));
 eq("completion-body",api.own.find(d=>d.name==="Original196Completion").body,"N 0 = orbit 196 clock ∧\n  ∀ u, u < clock → ¬ Palindrome (orbit 196 u)");
 add("completion-not-assumed",!api.own.find(d=>d.name==="LocalSelectorAntecedent").body.includes("Original196Completion"));
 const table=JSON.parse(I.MASK_TABLE),nodes=[table];let bound=false;
 while(nodes.length){const x=nodes.pop();if(!x||typeof x!=="object")continue;if(x.module==="P196.Direct196Overflow.MaskPopulation"&&x.source?.git_blob==="af781b458edd0809998f40cd1c162d2fd95a2a75")bound=true;for(const y of Object.values(x))if(y&&typeof y==="object")nodes.push(y);}add("mask-module-source",bound);
 for(const pin of ["7dd342ca6c84a6b49d5ad4ed903a4cf2f048ed5a","c3ece121ae6ece4d79fdf29c21553fb8f8239113","90718bebc431eb9f78afc10b2dc67413ee8175cb"])add("parent-peer:"+pin,I.SELECTOR_PEER_DECISION.includes(pin));
 eq("parent-peer-complete",JSON.parse(I.SELECTOR_PEER_RECEIPT).complete.git_blob,"eb0e11eaeaddf556da59e0c62e58555ae696217f");
 for(const k of ["lean","native","host","provider","ref","branch","workflow"]){add("execution-required:"+k,Object.prototype.hasOwnProperty.call(api.execution,k));eq("execution-zero:"+k,api.execution[k],0);}
 eq("not-actual196",api.exactScope.isActual196,false);add("folded-image-unresolved",diag.definitions.row0.includes("remains unresolved"));
 return {schema:"R390_SELECTOR_PHYSICAL_SOURCE_DATA_REPORT_V1",status:"SOURCE_API_AND_EXACT_INTEGER_DATA_ONLY_UNCOMPILED",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,scope:{source:H.ident(I.SOURCE),own:27,used:54,physicalRows:9,physicalTransitions:8,newEnumeration:0,kernelAdmissions:0}};
}
