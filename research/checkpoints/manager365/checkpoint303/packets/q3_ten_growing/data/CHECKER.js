function decl(s,n){
 const name=n.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const m=new RegExp("^(?:private )?(?:protected )?(?:noncomputable )?(?:def|theorem|structure|abbrev|lemma) "+name+"(?=[\\s(:{])","m").exec(s);
 if(!m)return null;
 const tail=s.slice(m.index+m[0].length);
 const e=/\n(?:private |protected |noncomputable )?(?:def|theorem|structure|abbrev|lemma) |\n#print |\nend(?:\s|$)/.exec(tail);
 return s.slice(m.index,e?m.index+m[0].length+e.index:s.length).trim();
}
function scanLean(text){
 let out="",i=0,block=0,str=false;
 while(i<text.length){
  if(block){if(text.slice(i,i+2)==="/-"){block++;i+=2;}else if(text.slice(i,i+2)==="-/"){block--;i+=2;}else{out+=text[i]==="\n"?"\n":" ";i++;}continue;}
  if(str){if(text[i]==="\\"&&i+1<text.length){out+="  ";i+=2;continue;}if(text[i]==='"')str=false;out+=" ";i++;continue;}
  if(text.slice(i,i+2)==="/-"){block=1;out+="  ";i+=2;continue;}
  if(text.slice(i,i+2)==="--"){while(i<text.length&&text[i]!=="\n"){out+=" ";i++;}continue;}
  if(text[i]==='"'){str=true;out+=" ";i++;continue;}
  out+=text[i++];
 }
 return out;
}
function binderArgs(binders){
 const s=scanLean(binders),ans=[];let i=0;
 while(i<s.length){
  if(/\s/.test(s[i])){i++;continue;}
  if(!"([{".includes(s[i]))throw Error("unexpected binder "+s.slice(i,i+40));
  const start=i,stack=[s[i]];i++;let colon=-1;
  while(i<s.length&&stack.length){const c=s[i];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){const t=stack.pop();if("([{".indexOf(t)!==")]}".indexOf(c))throw Error("mismatched binder");}else if(c===":"&&stack.length===1&&colon<0)colon=i;i++;}
  if(stack.length)throw Error("unterminated binder");
  if(colon<0)throw Error("binder without type");
  ans.push(...s.slice(start+1,colon).trim().split(/\s+/));
 }
 return ans;
}
function balanced(s){
 s=scanLean(s);const stack=[];
 for(const c of s){if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){if(!stack.length||"([{".indexOf(stack.pop())!==")]}".indexOf(c))return false;}}
 return !stack.length;
}
function topAssign(s){
 const t=scanLean(s),stack=[];
 for(let i=0;i<t.length-1;i++){const c=t[i];if("([{".includes(c))stack.push(c);else if(")]}".includes(c))stack.pop();else if(!stack.length&&t.slice(i,i+2)===":=")return i;}
 return -1;
}
function examples(audit){
 const starts=[...audit.matchAll(/^example\b/gm)].map(m=>m.index);return starts.map((p,i)=>audit.slice(p,starts[i+1]??audit.length).trim());
}

function trimOwnerDecl(s,n){
 const d=decl(s,n); if(!d)throw Error("missing declaration "+n);
 const e=d.indexOf("\n\n/--"); return (e<0?d:d.slice(0,e)).trim();
}
function topColon(s){
 const t=scanLean(s),stack=[];
 for(let i=0;i<t.length;i++){const c=t[i];if("([{".includes(c))stack.push(c);else if(")]}".includes(c))stack.pop();else if(!stack.length&&c===":"&&t[i+1]!=="=")return i;}
 return -1;
}
function apiDecl(s,n,owner,kindOverride){
 const d=trimOwnerDecl(s,n),start=s.indexOf(d);
 if(start<0)throw Error("nonliteral declaration "+n);
 const ns=[...s.slice(0,start).matchAll(/^namespace\s+([^\n]+)$/gm)].at(-1)?.[1].trim()||"";
 const kind=kindOverride||(/^(?:private )?(\w+)/.exec(d)?.[1]);
 let p=topAssign(d),header=p<0?d:d.slice(0,p).trim();
 if(kind==="structure")header=d.slice(0,d.indexOf(" where")).trim();
 if(n==="carry")header="def carry (q : Nat → Nat) : Nat → Nat";
 const rest=header.replace(new RegExp("^(?:private )?(?:def|theorem|structure)\\s+"+n+"\\b"),"").trim();
 const c=topColon(rest);if(c<0)throw Error("missing type colon "+n);
 const binders=rest.slice(0,c).trim(),type=rest.slice(c+1).trim(),args=binderArgs(binders);
 const opens=[...s.matchAll(/^open .+$/gm)].map(m=>m[0]);
 return {name:n,qualified:ns+"."+n,namespace:ns,kind,header,binders,type,args,arity:args.length,
  body:p<0?null:d.slice(p+2).trim(),declaration:d,owner,offset:start,opens:[...new Set(opens)]};
}
function publicExample(d){
 if(d.kind==="theorem")return d.header.replace(new RegExp("^theorem\\s+"+d.name+"\\b"),"example")+" := by\n  exact "+d.qualified+" "+d.args.join(" ");
 const op=d.type==="Prop"?"↔":"=";
 return "example "+d.binders+" :\n    "+d.qualified+" "+d.args.join(" ")+" "+op+"\n    ("+d.body+") := by\n  exact "+(op==="↔"?"Iff.rfl":"rfl");
}

function parseTree(expr, leaves){
 const tokens=expr.match(/\.node|\.empty|leaf\d+|\d+|\(|\)/g)||[];let at=0;
 function go(){const t=tokens[at++];if(t==="("){const v=go();if(tokens[at++]!==")")throw Error("paren");return v;}if(t===".empty")return null;if(t?.startsWith("leaf")){if(!(t in leaves))throw Error("leaf "+t);return leaves[t];}if(t===".node"){const key=Number(tokens[at++]),rank=Number(tokens[at++]);const left=go(),right=go();return {key,rank,left,right};}throw Error("token "+t);}
 const out=go();if(at!==tokens.length)throw Error("trailing");return out;
}
function originalLookup(tree, word){
 const code=word.reduce((a,d)=>19*a+d,1),path=[];let n=tree;
 while(n){path.push(n.key);if(code===n.key)return {word,code,path,result:{some:n.rank}};n=code<n.key?n.left:n.right;}
 return {word,code,path,result:null};
}
function check(I,H){
 const checks=[];const ok=(name,pass)=>{checks.push({name,pass:!!pass});};
 for(const [k,v] of Object.entries(I)){ok("identity:"+k,JSON.stringify(H.ident(v.body))===JSON.stringify(v.identity));}
 const api=JSON.parse(I.api.body), inv=JSON.parse(I.inverse.body);
 const audits={public:I.publicAudit.body,extra:I.extraAudit.body,full:I.fullAudit.body};
 for(const a of [...api.new_public,...api.added_imported]){
  const owner=Object.values(I).find(v=>v.identity.git_blob===a.owner.git_blob);
  ok("whole-owner:"+a.qualified,!!owner&&owner.body.includes(a.declaration));
  ok("full-header:"+a.qualified,a.declaration.startsWith(a.header));
  ok("balanced-declaration:"+a.qualified,balanced(a.declaration));
  ok("ordered-arity:"+a.qualified,binderArgs(a.binders).length===a.arity);
  const assertion=a.assertion||publicExample(a);
  ok("full-audit-application:"+a.qualified,audits.full.includes(assertion));
  ok("one-axiom-query:"+a.qualified,audits.full.split("#print axioms "+a.qualified+"\n").length===2);
 }
 const inherited=I.oldAudit.body.replace(/^import .+\n/gm,"").trim();
 ok("whole-parent-audit",I.fullAudit.body.includes(inherited));
 const allExamples=examples(I.fullAudit.body);
 ok("full86-examples",allExamples.length===86);
 ok("full86-queries",(I.fullAudit.body.match(/^#print axioms /gm)||[]).length===86);
 let arity=0;for(const e of allExamples){const p=topAssign(e),h=(p<0?e:e.slice(0,p)).replace(/^example\b/,"").trim();const c=topColon(h);if(c<0)throw Error("example colon");arity+=binderArgs(h.slice(0,c)).length;}
 ok("full423-explicit-and-implicit-arguments",arity===423);
 ok("new-public6-49",api.new_public.length===6&&api.new_public.reduce((n,a)=>n+a.arity,0)===49);
 ok("added19-40",api.added_imported.length===19&&api.added_imported.reduce((n,a)=>n+a.arity,0)===40);
 ok("body-check-inventory51",api.inventory.whole.body_checks===51&&api.added_imported.filter(a=>a.kind==="def").length===9);
 const parentRet=apiDecl(I.oldActual.body,"retain_same_ten_incoming_history",I.oldActual.identity);
 const newRet=api.new_public.find(a=>a.name==="retain_same_ten_growing_history");
 const newAt=api.new_public.find(a=>a.name==="TenGrowingHistoryAt");
 const oldAt=apiDecl(I.oldActual.body,"TenIncomingHistoryAt",I.oldActual.identity);
 ok("exact-original-nine-binders",parentRet.binders===newRet.binders&&newRet.arity===9);
 ok("complete-parent-return-first",newRet.type.startsWith("("+parentRet.type+") ∧"));
 ok("complete-parent-predicate-body-retained",newAt.body.includes(oldAt.body));
 ok("entire-old-supplied-record-first",newAt.body.startsWith("TenIncomingHistoryAt t W P w d p g ∧"));
 for(const op of inv.operations){ok("add-only:"+op.path,op.before===null&&op.operation==="add"&&H.ident(op.after).git_blob===op.after_identity.git_blob);}
 for(const c of api.private_copies.raw.declarations){ok("literal-raw-copy:"+c.name,I.oldRaw.body.includes(c.body)&&I.raw.body.includes(c.body));}
 ok("literal-private-prefix-transport",I.actualPrefixDonor.body.includes(api.private_copies.actual_prefix.body)&&I.actual.body.includes(api.private_copies.actual_prefix.body));
 ok("literal-premise-preparation",I.oldActual.body.includes(api.private_copies.actual_premise_preparation.body)&&I.actual.body.includes(api.private_copies.actual_premise_preparation.body));
 ok("one-original-call",(I.actual.body.match(/retain_same_ten_incoming_history t P d p g ht old fourth start/g)||[]).length===1);
 ok("no-new-predecessor-call",!I.actual.body.includes("previous_columns"));
 ok("derived-clock101",I.actual.body.includes("have age : 101 ≤ t - 9 := by omega"));
 ok("same-a-prefix-membership",I.actual.body.includes("actual_prefix_mem (t - 9) L a (by omega) ha"));
 ok("exact-q17-guard",I.actual.body.includes("columnSum w W 4 = 17 →\n      columnSum r M 5 ≤ 11 ∧ columnSum u U 5 ≤ 3"));
 ok("raw5-to6-room",I.raw.body.includes("have index : L - 1 - 1 = 3 := by omega"));
 ok("raw6-to7-room",I.raw.body.includes("have index : L - 1 - 0 = 5 := by omega"));
 ok("same-b-carry",I.actual.body.includes("GrowingTenJoin L (carry (columnSum w W) 5)"));
 ok("exact-r-to-u-balance-used",I.raw.body.includes("uBalance, arms")&&I.raw.body.includes("have rb6 : carry r (M - 6) ≤ 1"));
 ok("both-original-arm-results",api.new_public.find(a=>a.name==="GrowingTenJoin").body.includes("b = 0 ∧")&&api.new_public.find(a=>a.name==="GrowingTenJoin").body.includes("b = 1 ∧ r 5 ≤ 11 ∧ u 5 ≤ 3"));
 for(const k of ["raw","actual"]){ok("no-proof-placeholder:"+k,!/\b(sorry|admit|native_decide|axiom)\b/.test(scanLean(I[k].body).replace(/#print axioms[^\n]*/g,"")));ok("default-resources:"+k,!/set_option (maxHeartbeats|maxRecDepth)/.test(I[k].body));}
 const leaves={};for(const key of ["data0","data1"]){for(const m of I[key].body.matchAll(/^def (leaf\d+) : CodeTree := (.+)$/gm))leaves[m[1]]=parseTree(m[2],leaves);}
 const tree=parseTree(I.tree.body.match(/^def fset : CodeTree := (.+)$/m)[1],leaves);
 const look=JSON.parse(I.lookup.body);
 for(const w of [[10,18,0],[10,18,9]]){const r=originalLookup(tree,w),expected=look.results.find(x=>JSON.stringify(x.word)===JSON.stringify(w));ok("original-lookup:"+w.join(","),JSON.stringify(r)===JSON.stringify(expected)&&r.result?.some===0);}
 ok("wordCode-definition-join",I.codeCert.body.includes("theorem wordCode_eq (w : List Nat) : wordCode w = w.foldl codeStep 1 := rfl"));
 ok("existing-closed-init",I.fwdFinal.body.includes("theorem closed : fset.All")&&I.fwdFinal.body.includes("theorem init : Mem fset (wordPrefix q100 3)"));
 const admission=JSON.parse(I.oneTenAdmission.body);ok("later-local-only-OneTen",admission.status==="LOCAL_ADMITTED_FROM_ORIGINAL_THREE_GATES_NO_NEW_PROOF_EXECUTION"&&admission.current_proof_execution===0&&admission.object.git_blob==="b545380e49a349699df83410078e21ee87327a0d");
 function add(...vs){const r={};for(const v of vs)for(const[k,x]of Object.entries(v))r[k]=(r[k]||0)+x;return Object.fromEntries(Object.entries(r).filter(([k,x])=>x!==0).sort());}
 const eq4={r4:1,c5:10,beta3:10,a4:-1,a3:-1,c4:-1,beta4:-1};
 const third={a3:1,c4:1,constant:-3,beta3:-10};
 const minusR4={r4:-1,constant:3,b:1};
 ok("symbolic-fourth-join",JSON.stringify(add(eq4,third,minusR4))===JSON.stringify(add({b:1,c5:10,a4:-1,beta4:-1})));
 const eq5={r5:1,c6:10,beta4:10,a5:-1,a4:-1,c5:-1,beta5:-1};
 const fourth={a4:1,b:-1,c5:-9},same={c5:10,beta4:-10};
 ok("symbolic-fifth-join",JSON.stringify(add(eq5,fourth,same))===JSON.stringify(add({r5:1,c6:10,a5:-1,b:-1,beta5:-1})));
 return {status:checks.every(x=>x.pass)?"PASS_DATA_SOURCE_ONLY":"FAIL_DATA",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,failed:checks.filter(x=>!x.pass),native_runs:0,finite_sweeps:0,table_queries:2};
}
