function reviewOneOne13(input){
const {H,U,bareDecl}=new Function(input.utilities+"return{H,U,bareDecl};")(),checks=[],certificates=[];
function check(label,pass,detail){checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(label);}
const ws=s=>s.replace(/\s+/g,""),name="nongrowing_one_one_zero_reflected_range",sig=U.signature(input.source,name),aud=U.signature(input.audit,"audit_"+name);
check("source exact",H.textPin(input.source).git_blob==="fb5b2551b58bc4cc03ec2b657bface99e0c61a59");
check("audit exact",H.textPin(input.audit).git_blob==="f669d9119193a079b5a492dc4e521fc6b7d68cf7");
check("donor exact",H.textPin(input.donor).git_blob==="4d074a92bc0ef718e8a1d958c028fbea37d5e43c");
check("original13 names",JSON.stringify(sig.names)===JSON.stringify(["d","u","r","L","i","hd","hu","hr","hi","hNG","hMaps","hLow","hBack"]));
check("complete imported type",ws(sig.source_type)===ws(aud.source_type));
check("metadata complete type",ws(sig.source_type)===ws(input.metadata.complete_type));
for(const h of["back_bit","nongrowing_balance","column_constraints"])check("literal reused "+h,bareDecl(input.source,h)===bareDecl(input.donor,h));
check("Foundation sole import",(input.source.match(/^import /gm)||[]).length===1&&input.source.startsWith("import P196.Foundations.LychrelDigitSums\n"));
check("no placeholders or new axiom",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(input.source+"\n"+input.audit));
check("no Q or S V premise",!/\b[qsvw]\b/.test(sig.binderText));
check("both exact NG calls",ws(input.source).includes("nongrowing_balancedLihdhihNG.1")&&ws(input.source).includes("nongrowing_balanceuLihuhihNG.2"));
for(const [v,h]of[["d","hd"],["u","hu"],["r","hr"]])check("column operand "+v,ws(input.source).includes("column_constraints"+v+"Li"+h+"hi"));
check("supplier arities5 and6",U.signature(input.donor,"column_constraints").names.length===5&&U.signature(input.donor,"nongrowing_balance").names.length===6);
check("complete audit13 call",ws(input.audit).includes(ws("exact P196.Direct196Nongrowth.NongrowingOneOneFutureRange."+name+" "+sig.names.join(" "))));
check("source and imported axiom queries",[input.source,input.audit].every(s=>s.includes("#print axioms P196.Direct196Nongrowth.NongrowingOneOneFutureRange."+name)));
const v=(name,kind,vector,multiplier=1)=>({name,kind,vector,multiplier});
function sum(rows){const t={};for(const r of rows){if(!Number.isInteger(r.multiplier)||(r.kind!=="eq"&&r.multiplier<0))throw Error("Illegal certificate weight");for(const[k,x]of Object.entries(r.vector))t[k]=(t[k]||0)+r.multiplier*x;}for(const k of Object.keys(t))if(t[k]===0)delete t[k];return t;}
function cert(label,rows){const total=sum(rows);check(label,Object.keys(total).length===1&&total.one<0,total);certificates.push({label,rows,total,quantification:"all Nat values satisfying the bound exact helper statements; no bounded scalar search"});}
cert("U lower9",[v("reflected U lower","ge",{U:1,ub:1,one:-10}),v("following U bit upper1","ge",{one:1,ub:-1}),v("negated U>=9","ge",{one:8,U:-1})]);
cert("U nextlower cannot0",[v("U>=9","ge",{U:1,one:-9}),v("ordinary U upper","ge",{U1:10,one:8,U:-1}),v("U1=0 binary case","eq",{U1:1},-10)]);
cert("R nextlower0",[v("R<=9","ge",{one:9,R:-1}),v("ordinary R lower","ge",{R:1,R1:-10}),v("negation R1=0 over Nat","ge",{R1:1,one:-1},10)]);
cert("U upper14",[v("R<=9","ge",{one:9,R:-1}),v("exact UR after U1=1","eq",{R:1,one:19,U:-2,ub:-1}),v("negated U<=14","ge",{U:1,one:-15},2),v("Nat following U bit","ge",{ub:1})]);
cert("D lower4 in D1zero",[v("DU with D1zero","eq",{U:1,D:-2,one:-1,db:-1},-1),v("U>=9","ge",{U:1,one:-9}),v("negated D>=4","ge",{one:3,D:-1},2),v("following D bit upper1","ge",{one:1,db:-1})]);
cert("D upper6 in D1zero",[v("DU with D1zero","eq",{U:1,D:-2,one:-1,db:-1}),v("U<=14","ge",{one:14,U:-1}),v("negated D<=6","ge",{D:1,one:-7},2),v("Nat following D bit","ge",{db:1})]);
cert("D lower9 in D1one",[v("ordinary D lower after D1=1","ge",{D:1,one:-9}),v("negated D>=9","ge",{one:8,D:-1})]);
cert("D upper9",[v("reflected D upper at back0","ge",{one:9,D:-1,db:-1}),v("Nat following D bit","ge",{db:1}),v("negated D<=9","ge",{D:1,one:-10})]);
cert("D9 forces following D back0",[v("reflected D upper after D9","ge",{db:-1}),v("negation db0","ge",{db:1,one:-1})]);
cert("D9 forces R0",[v("UR after U9","eq",{R:1,one:1,ub:-1},-1),v("following U bit upper1","ge",{one:1,ub:-1}),v("negated R0 over Nat","ge",{R:1,one:-1})]);
function identity(label,rows,expected){const got=sum(rows),norm=o=>JSON.stringify(Object.fromEntries(Object.entries(o).filter(([,x])=>x!==0).sort(([a],[b])=>a.localeCompare(b))));check(label,norm(got)===norm(expected),got);certificates.push({label,rows,total:got,equals:expected,kind:"exact affine identity"});}
for(const D of[4,5,6]){
 identity("D"+D+" gives U",[
 v("DU","eq",{U:1,D1:10,D:-2,one:-1,db:-1}),v("D fixed","eq",{D:1,one:-D},2),v("D1zero","eq",{D1:1},-10)],{U:1,one:-(2*D+1),db:-1});
 identity("D"+D+" gives R",[
 v("UR reduced","eq",{R:1,one:19,U:-2,ub:-1}),v("current U exact","eq",{U:1,one:-(2*D+1),db:-1},2)],{R:1,one:17-4*D,db:-2,ub:-1});
}
identity("D9 gives U9",[v("DU","eq",{U:1,D1:10,D:-2,one:-1,db:-1}),v("D9","eq",{D:1,one:-9},2),v("D1one","eq",{D1:1,one:-1},-10),v("dbzero","eq",{db:1})],{U:1,one:-9});
identity("R0 gives following U back1",[v("UR with U9","eq",{R:1,one:1,ub:-1}),v("Rzero","eq",{R:1},-1)],{one:1,ub:-1});
check("binary D1 bound supplied by exact helper",ws(U.signature(input.donor,"column_constraints").returnType).includes("carryq(i+1)≤1"));
const dClause=input.source.match(/have hDCases :([\s\S]*?):= by omega/)[1];const actualD=[...dClause.matchAll(/d i=(\d+)/g)].map(m=>Number(m[1]));const expectedD=Array.from({length:6-4+1},(_,j)=>j+4).concat([9]);check("source D alternatives match proved interval and high branch",JSON.stringify(actualD)===JSON.stringify(expectedD),{actualD,expectedD});
const witness={D:5,U:11,R:4,D1:0,U1:1,R1:0,db:0,ub:1};
check("retained D5 local scalar witness",witness.U+10*witness.D1===2*witness.D+1+witness.db&&witness.R+20===2*witness.U+1+witness.ub&&witness.R===3+2*witness.db+witness.ub,witness);
return{schema:"p196-one-one13-author-source-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks,check_count:checks.length,certificates,full_arity:13,supplier_operands:27,audit_arguments:13,source:H.textPin(input.source),audit:H.textPin(input.audit),complete_type:sig.source_type,source_corrections:0,audit_corrections:0,native:null,old_supplier_program_replays:0,scope:"All four D alternatives and correlated free reflected bits retained. The D5 witness is local scalar compatibility, not an actual196 realization. No Qzero/S-V-back-zero/following guard premise.",author_findings:5};
}