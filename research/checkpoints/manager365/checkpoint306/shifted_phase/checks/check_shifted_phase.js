(function(input,H){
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


const checks=[];
function check(label,condition,detail=null){checks.push({label,pass:!!condition,detail});}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const files=input.files,api=JSON.parse(files.api.body),inverse=JSON.parse(files.inverse.body);
for(const [label,f]of Object.entries(files)){check(label+" identity",same(H.ident(f.body),f.identity));}
const sourceBySha=new Map([files.raw,files.actual,files.balanceOwner].map(f=>[f.identity.git_blob,f]));
const publicAPI=api.new_public,extraAPI=api.additional_imported;
function expectedExample(d){
 if(d.equation_style)return "example "+d.binders+" :\n    "+d.qualified+" f s =\n    (fun\n      | 0 => 0\n      | n + 1 => IntervalSum f s n + f (s + n)) := by\n  funext n\n  cases n <;> rfl";
 return publicExample(d);
}
for(const d of publicAPI.concat(extraAPI)){
 const owner=sourceBySha.get(d.owner.git_blob);
 const target=publicAPI.includes(d)?(d.namespace.endsWith("Core")?files.rawAudit:files.actualAudit):files.extraAudit;
 check(d.name+" exact owner declaration",!!owner&&owner.body.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
 check(d.name+" literal header",!!owner&&owner.body.includes(d.header));
 check(d.name+" ordered full binders",same(binderArgs(d.binders),d.args)&&d.args.length===d.arity);
 check(d.name+" balanced full type",balanced(d.header));
 const p=topAssign(d.declaration);
 const body=d.equation_style?d.declaration.slice(d.declaration.indexOf("\n  |")).trim():(p<0?null:d.declaration.slice(p+2).trim());
 check(d.name+" exact body metadata",body===d.body);
 check(d.name+" full argument/body audit",target.body.includes(expectedExample(d)));
 check(d.name+" exact axiom query",target.body.includes("#print axioms "+d.qualified+"\n"));
}
for(const [label,file]of[["raw",files.raw],["actual",files.actual]]){
 check(label+" delimiters",balanced(file.body));
 check(label+" no admissions",!/(^|\n)\s*(axiom|opaque)\s|\bsorry\b|\badmit\b|native_decide/.test(file.body));
 check(label+" fixed options",same([...file.body.matchAll(/^set_option .+$/gm)].map(x=>x[0]),["set_option autoImplicit false","set_option Elab.async false"]));
}
const combine=parts=>{
 const imports=[...new Set(parts.flatMap(s=>[...s.matchAll(/^import .+$/gm)].map(m=>m[0])))];
 return imports.join("\n")+"\n\n"+parts.map(s=>s.replace(/^import .+\n/gm,"").trim()).join("\n\n")+"\n";
};
check("public audit exact assembly",combine([files.rawAudit.body,files.actualAudit.body])===files.publicAudit.body);
check("whole audit exact assembly",combine([files.parentAudit.body,files.publicAudit.body,files.extraAudit.body])===files.fullAudit.body);
const inv=xs=>({queries:xs.length,arguments:xs.reduce((n,d)=>n+d.arity,0),body_checks:xs.filter(d=>d.kind!=="theorem").length});
check("raw 11/119/4 inventory",same(inv(publicAPI.filter(d=>d.owner.git_blob===files.raw.identity.git_blob)),{queries:11,arguments:119,body_checks:4}));
check("actual 5/41/3 inventory",same(inv(publicAPI.filter(d=>d.owner.git_blob===files.actual.identity.git_blob)),{queries:5,arguments:41,body_checks:3}));
check("public 16/160/7 inventory",same(inv(publicAPI),api.inventory.public));
check("extra 13/122/8 inventory",same(inv(extraAPI),api.inventory.additional_imported));
check("full 153 queries",([...files.fullAudit.body.matchAll(/^#print axioms /gm)]).length===153);
check("full 153 complete examples",([...files.fullAudit.body.matchAll(/^example\b/gm)]).length===153);
check("full 1045 explicit arguments",763+inv(publicAPI).arguments+inv(extraAPI).arguments===1045);
check("full 87 body assertions",72+inv(publicAPI).body_checks+inv(extraAPI).body_checks===87);
const oldPublic=JSON.parse(files.parentAPI.body).new_public;
const oldRoot=oldPublic.find(d=>d.name==="retain_same_ten_continuation");
const newRoot=publicAPI.find(d=>d.name==="retain_same_ten_shifted_phase");
check("original nine exact complete binder block",oldRoot.binders===newRoot.binders&&newRoot.arity===9);
const oldAt=oldPublic.find(d=>d.name==="TenContinuationAt"),oldTop=oldPublic.find(d=>d.name==="ActualTenContinuationHistory");
const newAt=publicAPI.find(d=>d.name==="TenShiftedPhaseAt"),newTop=publicAPI.find(d=>d.name==="ActualTenShiftedPhaseHistory");
check("whole prior At first conjunct plus literal body",newAt.body.startsWith("TenContinuationAt t W P w d p g ∧\n  "+oldAt.body.trimStart()));
check("whole prior root first conjunct plus literal body",newTop.body.startsWith("ActualTenContinuationHistory t P d p g ∧\n  "+oldTop.body.trimStart()));
check("one parent original-nine call",files.actual.body.split("have parent := retain_same_ten_continuation t P d p g ht old fourth start").length===2);
check("no new predecessor or choice",!files.actual.body.includes("previous_columns")&&!files.actual.body.includes("Classical.choose")&&!files.actual.body.includes("canonical_unique"));
check("same witnesses reconstructed literally",files.actual.body.includes("oldAncestors, v, V, hv, stepV, vmap, vports, vmem, qdigits,")&&files.actual.body.includes("r, M, hr, stepR, widthR, mapR, a, L, ha, stepA, widthA, mapA, ports,"));
for(const n of api.private_copies.names){
 check(n+" literal private proof copy",decl(files.raw.body,n)===decl(files.parentRaw.body,n));
}
for(const op of inverse.operations){
 const f=op.path.endsWith("TwoEntryTenShiftedPhaseCore.lean")?files.raw:files.actual;
 check(op.path+" exact creation body",op.before===null&&op.after_body===f.body&&same(op.after,f.identity));
}
const span=inverse.proof_only_span;
check("raw draft forward proof-only span",files.rawDraft.body.split(span.before).length===2&&files.rawDraft.body.replace(span.before,span.after)===files.raw.body);
check("raw draft reverse proof-only span",files.raw.body.split(span.after).length===2&&files.raw.body.replace(span.after,span.before)===files.rawDraft.body);
for(const d of publicAPI.filter(d=>d.owner.git_blob===files.raw.identity.git_blob)){
 let original=decl(files.rawDraft.body,d.name);
 check(d.name+" original raw header unchanged",original.includes(d.header));
 if(d.kind==="def")check(d.name+" original definition unchanged",original===d.declaration);
}
const oldAPI=JSON.parse(files.apiDraft.body),restored=JSON.parse(files.api.body);
const correction=restored.metadata_correction;delete restored.metadata_correction;
for(const c of correction.changes){const d=restored.new_public.find(d=>d.name===c.name);check(c.name+" metadata selected delta",same(d[c.key],c.after));d[c.key]=c.before;}
check("API exact metadata inverse",JSON.stringify(restored,null,2)+"\n"===files.apiDraft.body);
const graph=JSON.parse(files.graph.body);
for(const [n,f]of[[graph.new_nodes[0],files.raw],[graph.new_nodes[1],files.actual]]){
 check(n.module+" exact imports",same(n.imports,[...f.body.matchAll(/^import (.+)$/gm)].map(x=>x[1])));
 check(n.module+" exact selected identity",same(n.source,f.identity));
}
check("explicit variable multiplication expansion",files.raw.body.includes("simp only [IntervalSum, old, last, Nat.mul_succ]"));
check("true source-thirteen lower join",files.raw.body.includes("have rLower : 3 ≤ r j")&&files.raw.body.includes("have vLower : 12 ≤ v j"));
check("changed low reflected v inlet retained",files.raw.body.includes("(bv : carry v (W - (i + 1)) = 0)")&&files.raw.body.includes("rw [bvJ] at vBack"));
check("both remaining source pairs retained",files.raw.body.includes("a i = 14")&&files.raw.body.includes("r i = 4")&&files.raw.body.includes("a i = 9")&&files.raw.body.includes("r i = 9"));
check("actual room from old center",files.actual.body.includes("have room : 7 < L")&&files.actual.body.includes("nine_state_not_at_center P g 4 (Or.inl center) full4.1.1"));
check("same upstream high arm removed only by r5",files.actual.body.includes("have rElevenM : columnSum r M 5 = 11")&&files.actual.body.includes("rcases one with ⟨_one, _rBound, _uBound, low | highA⟩"));
check("full history has all true maps",files.actual.body.includes("have ng : ThreeNongrowingHistory")&&files.actual.body.includes("have growing : GrowingAncestralHistory"));
check("same supplied return retained",files.actual.body.includes("have oldReturn := current.2 k returnIndex hk exited before first")&&files.actual.body.includes("refine ⟨bound, first, oldReturn.2.2, ?_⟩"));
check("no new least return selection",!files.raw.body.includes(":= same_ancestral_return")&&!files.actual.body.includes("least_g_return")&&!files.actual.body.includes("same_first_return"));
check("full uniform interval conclusion",files.actual.body.includes("(∀ s n, 0 < s → s + n < W →")&&files.raw.body.includes("induction n with"));
check("exact same exit index",files.actual.body.includes("have endIndex : 6 + (k - 3) = 3 + k := by omega"));
check("count and original r5 retained",files.actual.body.includes("have count : k - 3 + 1 = k - 2 := by omega")&&files.actual.body.includes("simpa only [endIndex, count, previous, rEleven] using balance"));
const add=(x,y)=>{const z={...x};for(const[k,v]of Object.entries(y))z[k]=(z[k]||0)+v;return z;};
const prior={G:1,O:10,rprev:-32,rn:-32,RS:-64,I:-1};
const next={g:1,o:10,rnew:-32,rn:-32,i:-1};
const target={G:1,O:10,rprev:-32,rn:-64,RS:-64,I:-1,g:1,o:10,rnew:-32,i:-1};
const sum=add(prior,next);
check("symbolic interval induction coefficient identity",Object.keys(target).every(k=>sum[k]===target[k])&&Object.keys(sum).every(k=>target[k]===sum[k]));
const passed=checks.filter(c=>c.pass).length;
return {schema:"p196.same-ten-shifted-phase.author-data-checks.v1",status:passed===checks.length?"PASS_DATA_API_ONLY":"FAIL",total:checks.length,passed,failed:checks.filter(c=>!c.pass),checks,native:0,host:0,provider:0,finite_sweep:0,limits:"Text identities, complete API joins, exact source inverse and one symbolic coefficient normalization; not Lean parsing, elaboration or proof verification."};

})