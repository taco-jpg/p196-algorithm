"use strict";
function verifySixthRoot179(I) {
 const U=Function(I.original_input.byte_utility.raw+";return P196RawDataBytes;")();
 const P=Function(I.original_input.parser.raw+";return {declaration,parseExpression,flattenRight,normalized,maskComments};")();
 const A=I.original_input,F=A.files,G=JSON.parse(F.closure.content),T=JSON.parse(F.types.content);
 const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass});
 const identity=(s,p)=>{const v=U.rawIdentity(U.utf8Encode(s));return v.computed_git_blob===p.git_blob&&v.bytes===p.bytes&&v.sha256===p.sha256;};
 const s=F.source.content,a=F.audit.content,n="source35_selected_nongrowing_donor_sixth_correlation";
 const d=P.declaration(s,n),p=P.declaration(A.parent.source.content,"source35_selected_nongrowing_donor_fifth_parameter_zero");
 check("fixed source",F.source.git_blob==="bb048f273f56f07d35411ad70b841245c6740140");
 check("fixed audit",F.audit.git_blob==="dbc5dde19b4565cc4059cbff8a8f889a5e3cb81c");
 for(const [k,v] of Object.entries(F))check("whole "+k,identity(v.content,v));
 check("exact thirteen callers",d.arguments.length===13&&d.prefix.slice(d.prefix.indexOf("\n"))===p.prefix.slice(p.prefix.indexOf("\n")));
 check("recorded public header exact",d.header===T.full_header);
 check("complete imported header exact",a.includes(T.imported_header+" := by"));
 check("all arguments applied",P.normalized(a).includes(P.normalized(T.endpoint+" T L e q z y x r hT hq hDonor hq4 he")));
 check("same original donor definition",T.selected_definition==="babc3348d95c38e983c948a7913ece850b6a7bda");
 check("original parent result literal",T.result.startsWith(T.parent_full_result+" ∧"));
 check("sixteen retained and twenty-seven added",T.retained_parent_constructor_terms===16&&T.appended_physical_fields.length===27&&T.current_constructor_terms===43);
 for(const [i,f] of T.appended_physical_fields.entries())check("physical field "+i,T.result.includes(f));
 check("same parent invocation once",s.split("source35_selected_nongrowing_donor_fifth_parameter_zero\n").length-1===1);
 check("existing fifth supplier used once",s.split("three_nongrowing_fifth_columns\n").length-1===1);
 check("same three nongrowing joins",["hxColumns 5","hyColumns 5","hzColumns 5"].every(x=>s.includes(x)));
 check("same growing join",s.includes("rw [hrColumns 5 (by omega), hrl5, hdelay0"));
 check("actual width bound",s.includes("DecimalWidthGrowth.numeric196_width_bounds (T-13)")&&s.includes("have hL7 : 7 ≤ L := by omega"));
 check("only original late-time caller",d.arguments.filter(x=>x.name==="hT").length===1);
 check("all next low ports and reflected cuts retained",["hxl6","hyl6","hzl6","hAlpha","hBeta","hGamma","hRHigh6"].every(x=>s.includes(x)));
 check("no proof holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(P.maskComments(s)));
 check("complete closure size",G.nodes.length===24&&G.edges.length===35);
 const ids=new Map(G.nodes.map(x=>[x.module,x]));
 let edges=0;
 for(const node of G.nodes){
  const raw=A.source_closure_bodies[node.module];
  check("closure body "+node.module,typeof raw==="string"&&identity(raw,node));
  const actual=[...P.maskComments(raw).matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
  check("imports exact "+node.module,JSON.stringify(actual)===JSON.stringify(node.imports));
  for(const dep of actual)if(dep!=="Std"){edges++;check("dependency present "+node.module+" -> "+dep,ids.has(dep));}
 }
 check("actual project edges",edges===35);
 check("excluded alternate graph",!G.nodes.some(x=>x.git_blob.startsWith("f2aad"))&&G.selected_donor_definition==="babc3348d95c38e983c948a7913ece850b6a7bda");
 let zeroCells=0,triples=0,growingCells=0;
 for(let c=0;c<=18;c++)for(let h=0;h<=1;h++){
  if(Math.floor((c+h)/10)!==0)continue;
  zeroCells++;
  check("zero-port cell "+c+"/"+h,c+h<=9&&Math.floor(c/10)===0&&c%10+(c+h)%10===2*c+h);
 }
 for(let x=0;x<=18;x++)for(let alpha=0;alpha<=1;alpha++)for(let beta=0;beta<=1;beta++)for(let gamma=0;gamma<=1;gamma++){
  const y=2*x+alpha,z=2*y+beta,q=2*z+gamma;
  if(x+alpha>9||y+beta>9||z+gamma>9)continue;
  triples++;
  check("three actual zero-port equations "+[x,alpha,beta,gamma].join("/"),x<=2&&z===4*x+2*alpha+beta&&q===8*x+4*alpha+2*beta+gamma&&(x!==2||(alpha===0&&beta+gamma<=1)));
 }
 for(let r=0;r<=18;r++)for(let high=0;high<=1;high++){
  const x=(r+1)%10;
  if(Math.floor((r+high)/10)!==1||x>2)continue;
  growingCells++;
  check("growing zero-delay cell "+r+"/"+high,r===9+x&&Math.floor((r+1)/10)===1&&(x!==0||high===1));
 }
 check("nonvacuous cells",zeroCells>0&&triples>0&&growingCells>0);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-source35-sixth-root179-independent-result-v1",status:failed.length?"FAIL":"PASS_SOURCE_ONLY",checks:checks.length,failed,cells:{zero_port:zeroCells,three_join:triples,growing_zero_delay:growingCells},native_executed:false,global_realizability_claim:false,source_corrections:0,results:checks};
}
