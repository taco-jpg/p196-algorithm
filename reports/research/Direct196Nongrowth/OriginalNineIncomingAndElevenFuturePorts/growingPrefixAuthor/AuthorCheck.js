return function check(input) {
 const {H,U}=new Function(input.utilities+"return{H,U};")(), checks=[];
 const eq=(name,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({name,pass,actual:a,expected:b});if(!pass)throw Error(name);};
 const compact=s=>s.replace(/\s+/g," ").trim();
 for(const key of ["source","audit","foundation"]){const p=H.textPin(input[key]),q=input.expected[key];eq(key+" exact whole pin",[p.bytes,p.sha256,p.git_blob],[q.bytes,q.sha256,q.git_blob]);}
 const sig=U.signature(input.source,input.expected.endpoint);
 eq("full seven named arguments",sig.names,input.expected.arguments);
 eq("complete intended physical statement",compact(sig.source_type),compact(input.expected.type));
 const auditSig=U.signature(input.audit.replace("example (g","theorem imported_audit (g"),"imported_audit");
 eq("complete imported audit type",compact(auditSig.source_type),compact(sig.source_type));
 eq("audit seven argument application",/g W hg hRoom hGrow hPrefix hHigh/.test(input.audit),true);
 eq("Foundation-only import",input.source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]);
 eq("no custom axiom or proof hole",/\b(?:sorry|admit|axiom|unsafe)\b/.test(input.source+"\n"+input.audit),false);
 eq("one public theorem",input.source.match(/^theorem /gm)?.length,1);
 for(const [name,expected] of Object.entries(input.reuse.primitiveAPIs))eq(name+" complete reused API",U.signature(input.foundation,name).source_type,expected.source_type);
 eq("three interior call sites",input.source.match(/next_column_overflow_interior g W/g)?.length,3);
 eq("three reflected transition call sites",input.source.match(/folded_carry_transition g W/g)?.length,3);
 const assignments=[];
 for(let x=10;x<=18;x++)for(let r4=0;r4<=1;r4++){
  const low=[0,1,0,0,1],r3=Math.floor((x+r4)/10),r2=Math.floor((7+r3)/10),r1=Math.floor((2+r2)/10);
  const e0=11+1-10*low[1],e1=2+11+low[1]+r1-10*(low[2]+1),e2=7+2+low[2]+r2-10*(low[3]+r1),e3=x+7+low[3]+r3-10*(low[4]+r2);
  const row={x,r4,low,reflected:[r1,r2,r3,r4],output:[e0,e1,e2,e3]};
  eq("new arithmetic assignment "+x+"/"+r4,[r1,r2,r3,e0,e1,e2,e3+2],[0,0,1,2,4,9,x]);assignments.push(row);
 }
 return {schema:"root370-growing-11-2-7-high-prefix-author-report-v1",status:"PASS_SOURCE_API_AND_NEW_ARITHMETIC_CHECKS_UNCOMPILED",checks:checks.length,failed:0,details:checks,assignments,finite_scope:"18 local arithmetic assignments; no complete-word realization or old proof replay.",selected:{source:input.expected.source,audit:input.expected.audit},full_public_arity:7,manual_findings:["The same g,W and terminal carry are retained.","All seven arguments are audited; G3 high is derived later from the original U3eleven row.","The three reflected-index identities include the original width room.","The output identity is E3+2=G3; no off-by-one subtraction is used.","Only preexisting Foundation column/carry equations are invoked.","Compilation, replay and imported audit remain pending."],source_builds:1,comparisons:1,source_edits:0,native:0};
};