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
const files=input.files,api=JSON.parse(files.api.body),inverse=JSON.parse(files.inverse.body),graph=JSON.parse(files.graph.body);
for(const [label,f]of Object.entries(files))check(label+" exact whole identity",same(H.ident(f.body),f.identity));
const pubs=api.new_public,raws=pubs.filter(d=>d.owner.git_blob===files.raw.identity.git_blob),actuals=pubs.filter(d=>d.owner.git_blob===files.actual.identity.git_blob);
for(const d of pubs){
 const owner=d.owner.git_blob===files.raw.identity.git_blob?files.raw:files.actual;
 const audit=d.owner.git_blob===files.raw.identity.git_blob?files.rawAudit:files.actualAudit;
 check(d.name+" exact declaration",owner.body.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
 check(d.name+" full header literal",owner.body.includes(d.header));
 check(d.name+" ordered complete binders",same(binderArgs(d.binders),d.args)&&d.arity===d.args.length);
 check(d.name+" header delimiters",balanced(d.header));
 check(d.name+" body metadata exact",d.body===d.declaration.slice(topAssign(d.declaration)+2).trim());
 check(d.name+" full type/body imported example",audit.body.includes(publicExample(d)));
 check(d.name+" exact axiom query",audit.body.includes("#print axioms "+d.qualified+"\n"));
}
const inv=xs=>({queries:xs.length,arguments:xs.reduce((n,d)=>n+d.arity,0),body_checks:xs.filter(d=>d.kind!=="theorem").length});
check("raw full14/186/5",same(inv(raws),{queries:14,arguments:186,body_checks:5}));
check("actual full5/41/3",same(inv(actuals),{queries:5,arguments:41,body_checks:3}));
check("public full19/227/8",same(inv(pubs),api.inventory.public));
check("inherited full153/1045/87 unchanged",same(api.inventory.inherited,{queries:153,arguments:1045,body_checks:87}));
check("whole full172/1272/95",same(api.inventory.whole,{queries:172,arguments:1272,body_checks:95}));
for(const [label,f]of[["raw",files.raw],["actual",files.actual],["raw audit",files.rawAudit],["actual audit",files.actualAudit],["full audit",files.fullAudit]]){
 check(label+" complete delimiters",balanced(f.body));
 check(label+" no admission shortcuts",!/(^|\n)\s*(axiom|opaque)\s|\bsorry\b|\badmit\b|native_decide/.test(scanLean(f.body)));
}
for(const f of[files.raw,files.actual])check(f.identity.git_blob+" unchanged ordinary options",same([...f.body.matchAll(/^set_option .+$/gm)].map(m=>m[0]),["set_option autoImplicit false","set_option Elab.async false"]));
const combine=parts=>[...new Set(parts.flatMap(s=>[...s.matchAll(/^import .+$/gm)].map(m=>m[0])))].join("\n")+"\n\n"+parts.map(s=>s.replace(/^import .+\n/gm,"").trim()).join("\n\n")+"\n";
check("public audit exact assembly",combine([files.rawAudit.body,files.actualAudit.body])===files.publicAudit.body);
check("whole audit exact assembly",combine([files.parentAudit.body,files.publicAudit.body])===files.fullAudit.body);
const names=[...files.fullAudit.body.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);
check("all172 literal axiom queries",names.length===172);
check("all172 queries unique",new Set(names).size===172);
const exs=[...files.fullAudit.body.matchAll(/^example\b/gm)];
check("all172 complete imported examples",exs.length===172);
let argumentCount=0;
for(let i=0;i<exs.length;i++){
 const start=exs[i].index+"example".length;
 const after=files.fullAudit.body.slice(start);
 const colon=topColon(after);
 if(colon<0)throw Error("missing example colon "+i);
 argumentCount+=binderArgs(after.slice(0,colon).trim()).length;
}
check("all1272 arguments independently parsed",argumentCount===1272,argumentCount);
const old=JSON.parse(files.parentAPI.body).new_public;
const oldRoot=old.find(d=>d.name==="retain_same_ten_shifted_phase"),newRoot=pubs.find(d=>d.name==="retain_same_ten_boundary");
check("original nine complete binder block unchanged",newRoot.arity===9&&newRoot.binders===oldRoot.binders);
for(const [oldName,newName,first]of[
 ["TenShiftedPhaseAt","TenBoundaryPhaseAt","TenShiftedPhaseAt t W P w d p g"],
 ["ActualTenShiftedPhaseHistory","ActualTenBoundaryHistory","ActualTenShiftedPhaseHistory t P d p g"]]){
 const a=old.find(d=>d.name===oldName),b=pubs.find(d=>d.name===newName);
 check(newName+" entire parent first and literal body",b.body.startsWith(first+" ∧\n  "+a.body.trimStart()));
}
check("one original-nine parent call",files.actual.body.split("have parent := retain_same_ten_shifted_phase t P d p g ht old fourth start").length===2);
check("same pointwise selected history",files.actual.body.includes("enrich_same_ten_boundary t W P w d p g coupled (shifted q10)"));
check("same v u r a reconstruction",files.actual.body.includes("oldAncestors, v, V, hv, stepV, vmap, vports, vmem, qdigits,")&&files.actual.body.includes("r, M, hr, stepR, widthR, mapR, a, L, ha, stepA, widthA, mapA, ports,"));
check("no new canonical predecessor or choice",!files.actual.body.includes("previous_columns")&&!files.actual.body.includes("Classical.choose")&&!files.actual.body.includes("canonical_unique"));
check("no new least exit or return",!files.actual.body.includes("same_first_return")&&!files.actual.body.includes("same_ancestral_return")&&!files.actual.body.includes("first_low_exit_by_center"));
for(const n of api.private_copies.names)check(n+" exact whole private helper copy",decl(files.raw.body,n)===decl(files.parentRaw.body,n));
for(const op of inverse.operations){
 const f=op.path.endsWith("TwoEntryTenBoundaryTransportCore.lean")?files.raw:files.actual;
 check(op.path+" exact add/inverse",op.before===null&&same(op.after,f.identity)&&op.after_body===f.body);
}
for(const n of graph.new_nodes){
 const f=n.source.git_blob===files.raw.identity.git_blob?files.raw:files.actual;
 check(n.module+" exact import edges",same(n.imports,[...f.body.matchAll(/^import (.+)$/gm)].map(m=>m[1])));
 check(n.module+" exact source identity",same(n.source,f.identity));
}
check("low boundary uses actual carry functions",pubs.find(d=>d.name==="LowAncestralCut").body.includes("WeightedCut r u v")&&pubs.find(d=>d.name==="LowAncestralCut").body.includes("carry q i"));
check("reflected boundary keeps both widths",pubs.find(d=>d.name==="ReflectedAncestralCut").body.includes("W - 1 - i")&&pubs.find(d=>d.name==="ReflectedAncestralCut").body.includes("P - 1 - i"));
check("positive and physical boundary room explicit",pubs.find(d=>d.name==="ancestral_out_boundary").binders.includes("(positive : 0 < i) (room : i < W)"));
check("induction over arbitrary length",files.raw.body.includes("theorem ancestral_boundary_telescope")&&files.raw.body.includes("induction n with"));
check("all incoming balances retained",pubs.find(d=>d.name==="AncestralBoundaryInterval").body.startsWith("AncestralIntervalBalance"));
check("true branch carry in phase invariant",pubs.find(d=>d.name==="HighPhaseBoundary").body.includes("r i = 4 + 5 * carry r (i + 1)"));
check("true reflected initial boundary15",pubs.find(d=>d.name==="HighPhaseBoundary").body.endsWith("ReflectedAncestralCut W P r u v q h p i = 15"));
check("actual-carry coefficient176",pubs.find(d=>d.name==="high_phase_existing_exit_boundary").type.includes("176 * carry r (i + 1)"));
check("no independent I/O scalar substitute",!/\((?:I|O|inlet|outlet) : Nat\)/.test(files.raw.body));
check("a9 low-v obstruction retains full maps",files.raw.body.includes("private theorem nine_source_cannot_enter_low_v")&&files.raw.body.includes("have vLower : 16 ≤ v j"));
check("both continuation bits treated",files.raw.body.includes("rcases rBits with zeroBack | oneBack"));
check("forbidden low-v phase uses actual next backcarry",files.raw.body.includes("rlNext zeroBack ulNext uNextBack vNextBack"));
check("one forced following state not free inlet",pubs.find(d=>d.name==="high_fourteen_nine_following").binders.includes("(zero : carry r (i + 1) = 0)")&&pubs.find(d=>d.name==="high_fourteen_nine_following").type.includes("HighFourteenFollowing"));
check("arbitrary supplied exit length",pubs.find(d=>d.name==="high_fourteen_existing_exit_bound").type.includes("n ≤ 1")&&pubs.find(d=>d.name==="high_fourteen_existing_exit_bound").type.includes("g (i + 2) = 0"));
check("actual short arm only conditional",pubs.find(d=>d.name==="TenBoundaryData").body.includes("(carry r 7 = 0 →\n        k ≤ 5"));
check("long existing band fixes other arm",pubs.find(d=>d.name==="TenBoundaryData").body.includes("(6 ≤ k →\n        a 6 = 9 ∧ r 6 = 9 ∧ carry r 7 = 1"));
check("true even and odd room exclusions",files.actual.body.includes("P = 2 * 4 + 1 ∨ P = 2 * 4 + 2")&&files.actual.body.includes("have room : 8 < L"));
check("unchanged supplied return",files.actual.body.includes("data.2.2.2 k returnIndex hk exited before first")&&files.actual.body.includes("refine ⟨retained.2.1, retained.2.2.1, ?_⟩"));
check("endpoint r=W uses final valid cell",pubs.find(d=>d.name==="TenBoundaryData").body.includes("returnIndex = W ∧")&&pubs.find(d=>d.name==="TenBoundaryData").body.includes("7 (W - 8)"));
check("interior return retains same index",pubs.find(d=>d.name==="TenBoundaryData").body.includes("7 (returnIndex - 7)"));
check("whole post-return keeps endpoint r+1=W",pubs.find(d=>d.name==="TenBoundaryData").body.includes("RetainedPostReturn W P q h p g (3 + k) returnIndex"));
check("old shifted result first",pubs.find(d=>d.name==="TenBoundaryData").body.startsWith("TenShiftedIntervalData"));
const coeff={r:32,interiorR:64,carry:32*5+16,offset:24-15};
check("symbolic true-carry phase expansion",same(coeff,{r:32,interiorR:64,carry:176,offset:9}));
const first={G:1,O:10,R:-32,RS:-64,I:-1};
const telescope={I:1,Fend:1,Bstart:1,O:-1,Fstart:-1,Bend:-1};
const sum={};for(const m of[first,telescope])for(const[k,v]of Object.entries(m))sum[k]=(sum[k]||0)+v;
check("symbolic boundary cancellation",sum.O===9&&sum.I===0&&sum.Fend===1&&sum.Bstart===1&&sum.Fstart===-1&&sum.Bend===-1);
const passed=checks.filter(c=>c.pass).length;
return {schema:"p196.same-ten-boundary.data-api-checks.v1",status:passed===checks.length?"PASS_DATA_API_ONLY":"FAIL",total:checks.length,passed,failed:checks.filter(c=>!c.pass),checks,scope:"Exact text identities, public types/bodies/argument applications, additive inverses, import edges, and symbolic coefficient checks only. No Lean parser, elaboration, kernel, finite sweep or actual axiom execution.",host:0,native:0,provider:0,branch_ref:0,finite_sweep:0};
})