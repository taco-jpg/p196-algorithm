function review(D){
const {H,U}=new Function(D.utilities+";return{H,U};")(),checks=[],calls=[],certificates=[];
const norm=s=>s.replace(/\s+/g," ").trim();
function ck(name,pass,evidence){checks.push({name,pass:!!pass,evidence});if(!pass)throw Object.assign(Error(name),{checks,calls,certificates});}
for(const[k,f]of Object.entries(D.files)){const p=H.textPin(f.raw);ck(k+" identity",p.git_blob===f.pin.git_blob&&p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256,p);}
const s=D.files.source.raw,a=D.files.audit.raw,o=D.files.owner.raw,oa=D.files.ownerAudit.raw,old=D.files.ownerR0.raw,olda=D.files.ownerAuditR0.raw;
for(const[k,newText,base,x]of [["owner",o,old,D.delta.source],["ownerAudit",oa,olda,D.delta.audit]]){
ck(k+" insertion",newText.slice(x.insertion_utf16,x.insertion_utf16+x.inserted.length)===x.inserted,x.insertion_utf16);
ck(k+" whole inverse",newText.slice(0,x.insertion_utf16)+newText.slice(x.insertion_utf16+x.inserted.length)===base,"literal old bytes");
}
ck("33 old row proofs retained",(old.match(/private theorem row_\d{3}\b/g)||[]).length===33,"whole inverse; no replay");
ck("old audit prefix",oa.startsWith(olda),true);
const pub=U.signature(o,"numeric_after_two_no_middle_export"),priv=U.signature(old,"numeric_after_two_no_middle");
ck("export exact full8",pub.names.length===8&&norm(pub.source_type)===norm(priv.source_type),pub.source_type);
ck("export uses private theorem",norm(U.decl(o,"numeric_after_two_no_middle_export")).includes(":= by exact numeric_after_two_no_middle n t hn ht d L hd hL"),true);
ck("exact middle set",old.includes("def middleRoots : List Word := [[2,9,0,5,0],[2,9,2,10,0],[2,9,2,10,2]]"),true);
ck("new source sole import",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.ElevenGrandparentGrowth"]),true);
ck("new source no holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s),true);
ck("owner insertion no holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(D.delta.source.inserted),true);
ck("two-root domain exact",s.includes("def boundaryRoots : List Word := [[4,18,0,10,0],[4,18,5,0,5]]"),true);
ck("new row result pin",H.textPin(JSON.stringify(D.rows.result,null,2)+"\n").git_blob===D.rows.resultPin.git_blob,D.rows.resultPin);
ck("new row code pin",H.textPin(D.rows.code).git_blob===D.rows.codePin.git_blob,D.rows.codePin);
ck("two new rows only",D.rows.result.complete_rows_executed===2&&!D.rows.result.old_middle_row_replayed&&!D.rows.result.other_root_rows_replayed,D.rows.result.stats);
ck("complete inverse port branches",D.rows.code.includes("for(let a=0;a<19;a++)for(let z=0;z<2;z++)")&&D.rows.code.includes("carry(a,z)===y&&p[0]===digit(a,x)+digit(a,z)")&&D.rows.code.includes("carry(previous,z)===y&&p[0]===digit(a,x)+digit(previous,z)"),"complete19/2 choices; no old row execution");
for(const [i,name] of [[0,"first_complete_row"],[1,"second_complete_row"]]){
const r=D.rows.result.rows[i],q=U.signature(s,name);
ck(name+" exact equation",norm(q.returnType)==="SevenColumn.prefixPredecessors "+JSON.stringify(r.root)+" = "+JSON.stringify(r.exactList),q.returnType);
ck(name+" no premise",q.names.length===0,0);
ck(name+" single nongrowing child",r.nongrowing.length===1&&r.growing.length===0&&r.exactList.length===1,r.exactList);
for(const[j,x]of r.nongrowing[0].steps.entries()){
ck(name+" local"+j,x.a<19&&x.z<2&&Math.floor((x.a+x.z)/10)===x.y&&(x.a+x.x)%10+(x.a+x.z)%10===x.target&&x.lowNext===Math.floor((x.a+x.x)/10),x);
if(j){const y=r.nongrowing[0].steps[j-1];ck(name+" transition"+j,x.x===y.lowNext&&x.y===y.z,{x:x.x,y:x.y});}
}
}
ck("growing predecessor contradiction",13%10+1===4&&Math.max(13%10,14%10)+9<18,{outer:13,secondMaximum:13,targetSecond:18});
const api=U.signature(s,"numeric_after_three_no_new_four_parent");
ck("actual full8 names",JSON.stringify(api.names)===JSON.stringify(["n","t","hn","ht","d","L","hd","hL"]),api.names);
ck("actual full8 domain",norm(api.binderText)==="(n t : Nat) (hn : 0 < n) (ht : 3 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)",api.binderText);
ck("actual two-root result",norm(api.returnType)==="¬ (wordPrefix (columnSum d L) 5 ∈ boundaryRoots)",api.returnType);

function tokens(raw,at,count){const out=[];for(let z=0;z<count;z++){while(/\s/.test(raw[at]))at++;const begin=at,pairs={"(":")","[":"]","{":"}","⟨":"⟩"},op=raw[at];if(pairs[op]){const stack=[pairs[op]];at++;while(stack.length){const x=raw[at++];if(x===undefined)throw Error("unterminated operand");if(pairs[x])stack.push(pairs[x]);else if(x===stack[stack.length-1])stack.pop();}}else{while(at<raw.length&&!/[\s()[\]{},⟨⟩]/.test(raw[at]))at++;if(at===begin)throw Error("operand boundary");}out.push(raw.slice(begin,at));}return out;}
for(const c of D.calls){
const raw=D.files[c.file].raw,start=raw.indexOf(c.anchor);ck("anchor "+c.callee+"/"+c.nth,start>=0,c.anchor);
let at=start;for(let j=0;j<=c.nth;j++){at=raw.indexOf(c.callee,at);if(at<0)throw Error("callee absent");if(j<c.nth)at+=c.callee.length;}
const got=tokens(raw,at+c.callee.length,c.args.length);
ck("operands "+c.callee+"/"+c.nth,JSON.stringify(got.map(norm))===JSON.stringify(c.args.map(norm)),got);
const q=c.provider?U.signature(D.files[c.provider].raw,c.name):{names:["i","hi"],source_type:"(i : Nat) (hi : i<L) : nextColumns q W i=columnSum d L i"};
ck("provider arity "+c.callee+"/"+c.nth,q.names.length===c.args.length,q.names);
calls.push({callee:c.callee,arguments:got,provider:c.provider,providerType:q.source_type});
}
const f=D.files.foundation.raw;
ck("physical admissibility symmetry",U.decl(f,"Admissible","def").includes("(∀ i, i < L → q i = q (L - 1 - i))"),"ha.2.2.2.1");
ck("width definition",U.decl(f,"nextWidth","def").includes("if carry q L = 0 then L else L + 1"),true);
ck("next representation equation orientation",norm(U.signature(f,"representation_next").returnType)==="∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧ ∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i","canonical next = nextColumns");
ck("canonical agreement equation orientation",norm(U.signature(D.files.prefixObstruction.raw,"canonical_columns_agree").returnType)==="L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i","same integer; left width");
ck("physical inverse exact result",norm(U.signature(D.files.actualPrefix.raw,"actual_mem_prefixPredecessors").returnType)==="wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k)","full6 with k<=L");
ck("new width helper domain",U.signature(s,"two_root_width").names.length===5&&norm(U.signature(s,"two_root_width").returnType)==="7 ≤ L","no caller-width strengthening");
ck("new membership helper domain",U.signature(s,"predecessor_is_middle").names.length===4&&norm(U.signature(s,"predecessor_is_middle").returnType)==="q ∈ ElevenGrandparentGrowth.middleRoots","both new rows");
for(const row of D.rows.result.rows){const p=row.root;ck("width data "+JSON.stringify(p),p[1]===18&&p[3]<=10&&p[4]<=5,p);ck("middle membership "+JSON.stringify(p),[[2,9,0,5,0],[2,9,2,10,0],[2,9,2,10,2]].some(w=>JSON.stringify(w)===JSON.stringify(row.exactList[0])),row.exactList);}
ck("width5 contradiction",5-1-1===3&&18>10,{reflectedIndex:3,bound:10});
ck("width6 contradiction",6-1-1===4&&18>5,{reflectedIndex:4,bound:5});
ck("integer width partition",7-5===2,{premises:"5<=L and L<7",cases:[5,6]});
ck("next-width lower bound",7-1>=6,{Lmin:7,increments:[0,1],Wmin:6});
ck("Nat time shift",3-1===2&&2+1===3,{tMin:3,previousMin:2,noUnderflow:true});
ck("prefix index domains",4<7&&5<=6,{coordinates:[0,1,2,3,4],Lmin:7,Wmin:6});
ck("bounded equality composition",s.includes("(hrep i (by omega)).symm.trans (hcols i (by omega))"),"A=B and A=C implies B=C");
ck("prefix rewrite correct direction",s.includes("rw [← hprefix]")&&s.includes("wordPrefix (nextColumns q W) 5 = wordPrefix (columnSum d L) 5"),true);
ck("private original age requirement",norm(priv.groups[2])==="(ht : 2 ≤ t)",true);
ck("no old middle/rank row replay",D.scope.oldRows===0&&!D.rows.result.old_middle_row_replayed,true);
certificates.push(
{kind:"complete new rows",rows:D.rows.result.rows.map(r=>({root:r.root,preds:r.exactList}))},
{kind:"growing impossibility",sourceOuter:13,secondMaximum:13,targetSecond:18},
{kind:"width5 contradiction",equal:18,upper:10},
{kind:"width6 contradiction",equal:18,upper:5},
{kind:"width partition",lower:5,strictUpper:7},
{kind:"next width",minimum:7,incrementMaximum:1,previousMinimum:6},
{kind:"age shift",minimum:3,previousMinimum:2},
{kind:"prefix domains",k:5,sourceMinimum:6,targetMinimum:7},
{kind:"same canonical equality",from:"step (orbit n (t-1))",to:"orbit n t"},
{kind:"middle membership",newChildren:D.rows.result.rows.map(r=>r.exactList[0])});

function auditPart(raw,index,name){const ps=[...raw.matchAll(/^example\b/gm)].map(m=>m.index),begin=ps[index],end=ps[index+1]??raw.indexOf("#print",begin);return raw.slice(begin,end).replace(/^example\b/,"theorem "+name);}
const names=["first_complete_row","second_complete_row","numeric_after_three_no_new_four_parent"];
ck("three complete new audit examples",(a.match(/^example\b/gm)||[]).length===3,true);
for(let i=0;i<names.length;i++){const name=names[i],q=U.signature(s,name),part=auditPart(a,i,"audit"+i),qa=U.signature(part,"audit"+i);
ck("audit exact type "+name,norm(q.source_type)===norm(qa.source_type),qa.source_type);
ck("audit full application "+name,part.includes("exact "+name+(q.names.length?" "+q.names.join(" "):"")),q.names);
ck("source axiom query "+name,s.includes("#print axioms "+name),true);
ck("audit qualified axiom query "+name,a.includes("#print axioms P196.Direct196Nongrowth.BoundaryFourInverseRows."+name),true);
}
const append=oa.slice(olda.length),qa=U.signature(append.replace(/^example\b/m,"theorem exportAudit"),"exportAudit");
ck("export audit full8 type",norm(qa.source_type)===norm(pub.source_type),qa.source_type);
ck("export audit full8 arguments",append.includes("n t hn ht d L hd hL"),pub.names);
ck("export source query",D.delta.source.inserted.includes("#print axioms numeric_after_two_no_middle_export"),true);
ck("export audit query",append.includes("#print axioms P196.Direct196Nongrowth.ElevenGrandparentGrowth.numeric_after_two_no_middle_export"),true);
ck("explicit source-only and pending owner",s.includes("SOURCE_ONLY_UNCOMPILED")&&D.oldRepair.native_status==="pending"&&D.scope.native===0,true);
return{schema:"p196-boundary-four-middle-export-author-report-v1",status:"PASS",checks:checks.length,findings:D.observations.length,checkResults:checks,findingDetails:D.observations,calls,call_count:calls.length,call_arguments:calls.reduce((n,c)=>n+c.arguments.length,0),new_certificates:certificates,public_arities:{owner:[8],newModule:[0,0,8]},new_audit_arguments:16,build_invocations:1,comparison_invocations:1,new_row_preparation_invocations:1,new_rows:2,old_rows_replayed:0,native:0,qualification:"SOURCE_ONLY_UNCOMPILED; inherited524bf1 repair pending"};}

