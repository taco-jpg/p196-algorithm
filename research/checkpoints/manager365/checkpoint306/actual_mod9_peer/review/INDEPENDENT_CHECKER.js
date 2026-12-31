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
const check=(label,pass,detail=null)=>checks.push({label,pass:!!pass,detail});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const norm=s=>scanLean(s).replace(/\s+/g," ").replace(/\(\s+/g,"(").replace(/\s+\)/g,")").trim();
const f=input.files,complete=JSON.parse(f.complete.body),api=JSON.parse(f.api.body),inverse=JSON.parse(f.inverse.body);
for(const [name,file]of Object.entries(f))check(name+" whole identity",same(H.ident(file.body),file.identity));
for(const member of complete.members)check("author member "+member.path,same(H.ident(member.body),member.identity));
const owners=new Map(input.owners.map(x=>[x.identity.git_blob,x]));
for(const owner of input.owners)check("owner "+owner.identity.git_blob,same(H.ident(owner.body),owner.identity));
const keys=[...f.audit.body.matchAll(/^#print axioms ([^\n]+)$/gm)];
const blocks=keys.map((m,i)=>{const section=f.audit.body.slice(m.index,i+1<keys.length?keys[i+1].index:f.audit.body.length);return {qualified:m[1],text:section.slice(section.indexOf("example")).trim()};});
const table=new Map(blocks.map(b=>[b.qualified,b]));
for(const d of api.public.concat(api.imported)){
 const owner=owners.get(d.owner.git_blob);
 check(d.qualified+" exact declaration",!!owner&&owner.body.includes(d.declaration));
 const got=trimOwnerDecl(owner.body,d.name);
 check(d.qualified+" independent declaration extraction",got===d.declaration);
 const p=topAssign(got);
 const header=d.recursive_equations?got.slice(0,got.indexOf("\n  |")).trim():(p<0?got:got.slice(0,p).trim());
 check(d.qualified+" exact full header",header===d.header);
 check(d.qualified+" ordered full arguments",same(binderArgs(d.binders),d.args)&&d.args.length===d.arity);
 if(!d.recursive_equations)check(d.qualified+" literal body",got.slice(p+2).trim()===d.body);
 else check(d.qualified+" both recursive equations",got.includes("| 0 =>")&&got.includes("| "+(d.name==="orbit"?"k":"L")+" + 1 =>")&&d.body.includes("| 0 =>")&&d.body.includes("| i + 1 =>"));
 const b=table.get(d.qualified);
 check(d.qualified+" single audit query",keys.filter(k=>k[1]===d.qualified).length===1);
 if(!b){check(d.qualified+" complete example",false);continue;}
 const q=topAssign(b.text),head=b.text.slice(0,q).trim(),rest=head.replace(/^example\b/,"").trim(),colon=topColon(rest);
 const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim();
 check(d.qualified+" full audit binders",norm(binders)===norm(d.binders));
 if(d.kind==="theorem"){
  check(d.qualified+" full audit conclusion",norm(type)===norm(d.type));
  check(d.qualified+" ordered theorem application",norm(b.text.slice(q+2))===norm("by exact "+d.qualified+" "+d.args.join(" ")));
 }else{
  const op=d.type==="Prop"?"↔":"=";
  const expected=d.qualified+" "+d.args.join(" ")+" "+op+" ("+d.body+")";
  check(d.qualified+" complete definition assertion",norm(type)===norm(expected));
  check(d.qualified+" definition proof scope",d.recursive_equations?/funext\s+\w+[\s\S]*cases\s+\w+\s*<;>\s*rfl/.test(b.text):/(?:exact\s+Iff\.rfl|(?:exact\s+)?rfl)\s*$/.test(b.text));
 }
}
const inv=xs=>({queries:xs.length,arguments:xs.reduce((n,d)=>n+d.arity,0),body_checks:xs.filter(d=>d.kind!=="theorem").length});
check("public15/45/1 inventory",same(inv(api.public),{queries:15,arguments:45,body_checks:1}));
check("imported22/47/17 inventory",same(inv(api.imported),{queries:22,arguments:47,body_checks:17}));
check("full37/92/18 inventory",same(inv(api.public.concat(api.imported)),{queries:37,arguments:92,body_checks:18}));
check("full37 unique axiom queries",keys.length===37&&new Set(keys.map(k=>k[1])).size===37);
check("full37 examples",[...f.audit.body.matchAll(/^example\b/gm)].length===37);
for(const source of [f.core,f.mask]){
 check(source.identity.git_blob+" balanced delimiters",balanced(source.body));
 check(source.identity.git_blob+" no unproved admission",!/(^|\n)\s*(axiom|opaque)\s|\bsorry\b|\badmit\b|native_decide/.test(source.body));
 check(source.identity.git_blob+" fixed options",same([...source.body.matchAll(/^set_option .+$/gm)].map(x=>x[0]),["set_option autoImplicit false","set_option Elab.async false"]));
 check(source.identity.git_blob+" no hidden namespace variables",!/^\s*variable(?:s)?\s/m.test(source.body));
 check(source.identity.git_blob+" no actual age rebinding",!/(?:let|def|abbrev)\s+tau\b/.test(source.body));
}
for(const op of inverse.operations){
 const source=op.path.endsWith("TwoEntryTiledActualModNineCore.lean")?f.core:f.mask;
 check(op.path+" exact additive inverse",op.before===null&&op.after===source.body&&same(op.after_identity,source.identity));
}
const family=owners.get("a161cf9d18d1c461b0d4ce29e6f8c4766cf61cdf").body;
const base=trimOwnerDecl(family,"baseA");
const list=/\(\[([0-9,\s]+)\]\s*:\s*List Nat\)/.exec(base)[1].split(",").map(x=>Number(x.trim()));
check("full frozen21 coefficient list",same(list,input.profile.coefficients_0_through_20)&&list.length===21);
check("full21 sum148",list.reduce((a,b)=>a+b,0)===148);
check("last21..23 are default0",base.endsWith(".getD i 0")&&list.length===21);
check("full24 sum148",list.concat([0,0,0]).reduce((a,b)=>a+b,0)===148);
check("full24 period and21 truncation",trimOwnerDecl(family,"tiled").includes("i % 24")&&trimOwnerDecl(family,"L").includes("tiledWidth (extraBlocks k) 21"));
check("eleven k+1 blocks",trimOwnerDecl(family,"extraBlocks").includes("11 * k + 10")&&24*10+21===24*11-3);
check("width and true center affine join",same(input.profile.symbolic.width,input.profile.symbolic.truncated)&&same(input.profile.symbolic.width,input.profile.symbolic.center));
check("true even-k center slot10 is18",list[10]===18);
check("true odd-k center slot22 is0",22>=list.length);
check("center modular affine identities",132*2===24*11&&130===24*5+10&&132+130===24*10+22);
check("sum factor mod9",148*11===1628&&1628===9*180+8);
check("doubling invertible mod9",2*5===9+1);
check("actual seed residues",196===9*21+7&&196===3*65+1);
check("SAME canonical step conversion",f.core.body.includes("step_eq_word_value N d (oldest k) (L k) canonical columns"));
check("paired value not conflated withN",f.core.body.includes("have modular := Lychrel196.step_mod9 N")&&f.core.body.includes("apply double_mod_nine_cancel N (4 * (k + 1))"));
check("full generic age induction",f.core.body.includes("theorem orbit_mod_nine_phase (n tau : Nat)")&&f.core.body.includes("induction tau with")&&f.core.body.includes("rw [Lychrel196.step_mod9]"));
check("mod3 by actual step reduction",f.core.body.includes("congrArg (fun x => x % 3) (Lychrel196.step_mod9 n)")&&f.core.body.includes("orbit196_mod_three_nonzero tau (actualThree.trans familyThree)"));
check("conditional complete canonical membership",f.core.body.includes("(canonical : Canonical (orbit 196 tau) d (L k))")&&f.core.body.includes("(columns : ∀ i, i < L k → columnSum d (L k) i = oldest k i)"));
check("single SAME parent representation_next",f.mask.body.split("representation_next N d x M canonical columns").length===2);
check("full image columns orientation",f.mask.body.includes("(nextColumns i hi).trans (incoming.2.2 i hi)"));
check("full incoming retained first",f.mask.body.includes("CompleteIncoming k M x ∧\n    N % 9")&&f.mask.body.includes("CompleteIncoming k M x ∧ M = L k ∧"));
check("same full mask classification",f.mask.body.includes("(complete_incoming_iff k M x).mp incoming")&&f.mask.body.includes("(∀ i, i < L k → x i = blockParent choice i)"));
check("positive actual age and exact predecessor",f.mask.body.includes("(positiveAge : 1 ≤ tau)")&&f.mask.body.includes("Canonical (orbit 196 (tau - 1)) d M"));
check("derived successor clock",f.mask.body.includes("have clock : (tau - 1) + 1 = tau := by omega")&&f.mask.body.includes("simpa only [nextClock] using nextCanonical"));
check("no Original7 caller import",!f.core.body.includes("import P196.Direct196Nongrowth.TwoEntryActual")&&!f.mask.body.includes("import P196.Direct196Nongrowth.TwoEntryActual"));
check("reported conditional scope",JSON.parse(f.report.body).unproved_scope.includes("No Original7 caller-to-complete-family equality is supplied."));
const passed=checks.filter(x=>x.pass).length;
return {schema:"p196.mod9.independent-review-checks.v1",status:passed===checks.length?"PASS_SOURCE_API_DATA_ONLY_UNCOMPILED":"CHECK_FAILURE",total:checks.length,passed,failed:checks.filter(x=>!x.pass),checks,source_changes:0,host:0,native:0,provider:0,ref:0,scope:"Independent literal source/API/audit/inverse comparisons and fixed-profile arithmetic. No Lean parser, elaborator, kernel, orbit evaluation or parameter sweep."};
})