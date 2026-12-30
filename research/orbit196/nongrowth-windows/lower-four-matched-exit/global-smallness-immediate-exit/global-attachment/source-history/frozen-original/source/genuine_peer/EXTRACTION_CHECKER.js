
function declaration(raw,name){
 const commands=[...raw.matchAll(/^(?:(?:private|protected|noncomputable)\s+)?(?:theorem|def|lemma|abbrev)\s+([A-Za-z_0-9']+)/gm)];
 const at=commands.find(x=>x[1]===name)?.index;
 if(at===undefined)throw Error("missing declaration "+name);
 const tail=raw.slice(at);
 const cut=tail.slice(1).search(/\n(?:(?:private|protected|noncomputable)\s+)?(?:theorem|def|lemma|abbrev)\s|\n#check|\n#print axioms|\nend /);
 return cut<0?tail:tail.slice(0,cut+1);
}
const T=(function(){
function norm(s){return s.replace(/\s+/g,"");}
function closing(ch){return ch==="("?")":ch==="["?"]":ch==="{"?"}":null;}
function topIndex(s,needle){
 const stack=[];
 for(let i=0;i<s.length;i++){
  if(stack.length===0&&s.startsWith(needle,i))return i;
  const c=closing(s[i]);
  if(c)stack.push(c);else if(")]}".includes(s[i])){if(stack.pop()!==s[i])throw Error("unbalanced delimiter");}
 }
 if(stack.length)throw Error("open delimiter");
 return -1;
}
function stripOuter(s){
 s=s.trim();
 for(;;){
  if(s[0]!=="(")return s;
  let depth=0,end=-1;
  for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")"&&--depth===0){end=i;break;}}
  if(end!==s.length-1)return s;
  s=s.slice(1,-1).trim();
 }
}
function iface(decl){
 const m=/^(?:theorem|def)\s+([A-Za-z_0-9']+)\s*/.exec(decl);if(!m)throw Error("not declaration");
 const rest=decl.slice(m[0].length);
 const colon=topIndex(rest,":");if(colon<0)throw Error("no result");
 const telesc=rest.slice(0,colon).trim(),rhs=rest.slice(colon+1);
 const eq=topIndex(rhs,":=");if(eq<0)throw Error("no definition body");
 const result=rhs.slice(0,eq).trim(),proof=rhs.slice(eq+2).trim();
 const binders=[];let i=0;
 while(i<telesc.length){
  if(/\s/.test(telesc[i])){i++;continue;}
  const start=i,endChar=closing(telesc[i]);if(!endChar)throw Error("binder parse "+telesc.slice(i,i+30));
  const stack=[endChar];i++;
  while(stack.length&&i<telesc.length){const c=closing(telesc[i]);if(c)stack.push(c);else if(")]}".includes(telesc[i])){if(stack.pop()!==telesc[i])throw Error("binder mismatch");}i++;}
  if(stack.length)throw Error("unclosed binder");
  const group=telesc.slice(start+1,i-1),k=topIndex(group,":");if(k<0)throw Error("binder colon");
  const names=group.slice(0,k).trim().split(/\s+/),type=group.slice(k+1).trim();
  for(const name of names)binders.push({name,type,bracket:telesc[start]});
 }
 return {name:m[1],telesc,binders,result,proof};
}
function conjuncts(s){s=stripOuter(s);const i=topIndex(s,"∧");if(i<0)throw Error("not conjunction");return[s.slice(0,i).trim(),s.slice(i+1).trim()];}
return {norm,stripOuter,iface,conjuncts,topIndex};})();
const X=(function(){
function tokens(s){
 const re=/\s+|(?:[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+)|[()∀∃,+\-*\/%=<>≤≥≠∧∨→¬]/gy;
 const out=[];let at=0;
 while(at<s.length){re.lastIndex=at;const m=re.exec(s);if(!m)throw Error("token at "+at+": "+s.slice(at,at+40));at=re.lastIndex;if(!/^\s+$/.test(m[0]))out.push(m[0]);}
 return out;
}
const BP={"→":[10,10],"∨":[20,20],"∧":[30,30],"=":[40,41],"≠":[40,41],"<":[40,41],"≤":[40,41],">":[40,41],"≥":[40,41],"+":[50,51],"-":[50,51],"*":[60,61],"/":[60,61],"%":[60,61]};
function parse(s){
 const ts=tokens(s);let i=0;
 function atom(){
  const t=ts[i++];if(t==="("){const n=expr(0);if(ts[i++]!==")")throw Error("close");return n;}
  if(t==="∀"||t==="∃"){const vs=[];while(ts[i]!==","){if(!ts[i]||!/^[_A-Za-z][A-Za-z0-9_'.]*$/.test(ts[i]))throw Error("quantifier binder");vs.push(ts[i++]);}i++;let b=expr(0);for(let j=vs.length-1;j>=0;j--)b={k:"q",q:t,v:vs[j],b};return b;}
  if(t==="¬")return {k:"not",a:expr(35)};
  if(!t||!/^[_A-Za-z0-9]/.test(t))throw Error("atom "+t);
  return {k:"id",v:t};
 }
 function starts(t){return !!t&&(t==="("||t==="∀"||t==="∃"||t==="¬"||/^[_A-Za-z0-9]/.test(t));}
 function expr(min){
  let l=atom();
  for(;;){
   const t=ts[i],bp=BP[t];
   if(bp&&bp[0]>=min){i++;l={k:"op",o:t,l,r:expr(bp[1])};continue;}
   if(starts(t)&&80>=min){l={k:"app",f:l,a:expr(81)};continue;}
   break;
  }return l;
 }
 const r=expr(0);if(i!==ts.length)throw Error("unconsumed "+ts.slice(i,i+20).join(" "));return r;
}
function sub(n,m){
 if(n.k==="id")return m[n.v]??n;
 if(n.k==="q"){const x={...m};delete x[n.v];return {...n,b:sub(n.b,x)};}
 if(n.k==="op")return {...n,l:sub(n.l,m),r:sub(n.r,m)};
 if(n.k==="app")return {...n,f:sub(n.f,m),a:sub(n.a,m)};
 if(n.k==="not")return {...n,a:sub(n.a,m)};
 throw Error("node");
}
function canon(n,env=[]){
 if(n.k==="id"){const i=env.lastIndexOf(n.v);return i<0?["f",n.v]:["b",env.length-1-i];}
 if(n.k==="q")return[n.q,canon(n.b,[...env,n.v])];
 if(n.k==="op")return[n.o,canon(n.l,env),canon(n.r,env)];
 if(n.k==="app")return["app",canon(n.f,env),canon(n.a,env)];
 if(n.k==="not")return["not",canon(n.a,env)];
}
function equal(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}
function flatten(n,op){return n.k==="op"&&n.o===op?[n.l,...flatten(n.r,op)]:[n];}
return {parse,sub,canon,equal,flatten};})();
return function currentAttachmentCheck(input,H){
 const checks=[];const check=(name,pass)=>{checks.push({name,pass:!!pass});};
 const d=declaration,n="same_complete_phase_b_global_small_four_immediate_exit",an="literal_"+n;
 for(const [name,b] of Object.entries(input)){check("whole input "+name,H.fingerprint(b.raw).git_blob_sha1===b.pin.git_blob_sha1);}
 const s=d(input.source.raw,n),a=d(input.audit.raw,an),old=d(input.original_source.raw,n),olda=d(input.original_audit.raw,an);
 check("entire original source declaration exact",s===old);
 check("entire original literal declaration exact",a===olda);
 const si=T.iface(s),ai=T.iface(a),hp=T.iface(d(input.head_source.raw,"same_complete_phase_b_transient_reflected_carries")),ha=T.iface(d(input.head_audit.raw,"literal_same_complete_phase_b_transient_reflected_carries"));
 check("31 source inputs",si.binders.length===31);check("31 full literal inputs",ai.binders.length===31);
 check("all source input names and types equal accepted global parent",T.norm(si.telesc)===T.norm(hp.telesc));
 check("literal input names and order",JSON.stringify(ai.binders.map(x=>x.name))===JSON.stringify(si.binders.map(x=>x.name)));
 const sp=T.conjuncts(si.result),ap=T.conjuncts(ai.result);
 check("whole accepted global source result retained",T.norm(T.stripOuter(sp[0]))===T.norm(T.stripOuter(hp.result)));
 check("whole accepted expanded global result retained",T.norm(T.stripOuter(ap[0]))===T.norm(T.stripOuter(ha.result)));
 const adAST=X.parse(T.iface(d(input.foundation.raw,"Admissible").split("/--")[0]).proof);
 function expandAd(z){
  if(z.k==="app"&&z.f.k==="app"&&z.f.f.k==="id"&&z.f.f.v==="Admissible")return X.sub(adAST,{L:z.f.a,q:z.a});
  if(z.k==="app")return {...z,f:expandAd(z.f),a:expandAd(z.a)};
  if(z.k==="q")return {...z,b:expandAd(z.b)};
  if(z.k==="op")return {...z,l:expandAd(z.l),r:expandAd(z.r)};
  return z;
 }
 ai.binders.forEach((b,i)=>check("expanded literal input "+b.name,X.equal(X.parse(b.type),expandAd(X.parse(ha.binders[i].type)))));
 const extra=X.parse(ap[1]),body=extra.b.r,ref=T.iface(d(input.lower_audit.raw,"literal_same_small_low110_four_six_eleven_lower_finite_exit"));
 check("entry quantified universally",extra.k==="q"&&extra.q==="∀"&&extra.v==="entry");
 check("existing selected entry is the sole local inlet",extra.b.k==="op"&&extra.b.o==="→");
 const originalResult=X.sub(X.parse(ref.result),{i:{k:"id",v:"entry"}});
 const originalState=X.sub(X.parse(ref.binders.find(x=>x.name==="state").type),{i:{k:"id",v:"entry"}});
 check("same full entry expansion",X.equal(extra.b.l,originalState));
 check("entire accepted242 expanded result retained",X.equal(body.l,originalResult));
 const eg=X.flatten(originalResult.r,"→"),ng=X.flatten(body.r,"→");
 check("same three conclusion guards",eg.length===4&&ng.length===4&&eg.slice(0,3).every((z,i)=>X.equal(z,ng[i])));
 const oe=eg.at(-1),ne=ng.at(-1);check("same existential witness form",oe.k==="q"&&oe.q==="∃"&&ne.k==="q"&&ne.q==="∃");
 let op=X.sub(oe.b,{[oe.v]:{k:"id",v:ne.v}}),np=ne.b;
 for(let j=0;j<4;j++){check("selected witness field "+j,op.k==="op"&&op.o==="∧"&&np.k==="op"&&np.o==="∧"&&X.equal(op.l,np.l));op=op.r;np=np.r;}
 check("entire actual LowerFourMatchedExit expansion retained",np.k==="op"&&np.o==="∧"&&X.equal(op,np.l));
 check("same finish equals original start",X.equal(np.r.l,X.parse(ne.v+"=((entry+1)+1)")));
 check("actual raw next P is zero or one",X.equal(np.r.r,X.parse("P ("+ne.v+"+1)=0 ∨ P ("+ne.v+"+1)=1")));
 check("exported immediate definition unchanged from original",d(input.core_source.raw,"ImmediateSmallLowerFourFirstMatchedExit").split("/--")[0]===d(input.original_source.raw,"ImmediateSmallLowerFourFirstMatchedExit").split("/--")[0]);
 const proof=T.norm(si.proof);
 check("exact full global parent call",proof.includes(T.norm("P196.Research.HeadTenTransientReflectedCarries.same_complete_phase_b_transient_reflected_carries A P U V W L i hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hPhase hBoundary hFuture")));
 check("exact actual242 call",proof.includes(T.norm("P196.Research.OneEightLow111FourLowerFiniteExit.same_small_low110_four_six_eleven_lower_finite_exit P U W L entry hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state")));
 check("same selected six-field witness obtained once",proof.includes(T.norm("obtain ⟨finish,after,room,states,nines,atExit⟩ := original242.2 four six eleven")));
 check("exact admittedCore call at original start and finish",proof.includes(T.norm("same_selected_lower_four_exit_is_immediate P U W L ((entry+1)+1) finish hQ hLW hcQ hcB hcC hsmall after room states nines atExit")));
 check("same selected witness returned",proof.endsWith(T.norm("exact ⟨finish,after,room,states,nines,atExit,refinement.1,refinement.2⟩")));
 check("source imports only Core and HeadTen",JSON.stringify(input.source.raw.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import OneEightLow111GlobalSmallFourImmediateExitCore","import HeadTenTransientReflectedCarries"]));
 check("audit imports only attachment",JSON.stringify(input.audit.raw.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import OneEightLow111GlobalSmallFourImmediateExitAttached"]));
 check("one source declaration and no helper copies",[...input.source.raw.matchAll(/^(?:(?:private|protected|noncomputable)\s+)?(?:theorem|def|lemma|abbrev)\s+/gm)].length===1);
 check("one literal declaration",[...input.audit.raw.matchAll(/^theorem\s+/gm)].length===1);
 check("source two exact queries",JSON.stringify(input.source.raw.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x)))===JSON.stringify(["#check "+n,"#print axioms "+n]));
 check("audit two exact queries",JSON.stringify(input.audit.raw.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x)))===JSON.stringify(["#check "+an,"#print axioms "+an]));
 check("no new admitted proof escapes",!/(^|\W)(?:sorry|admit|axiom|native_decide)(\W|$)/m.test(si.proof));
 check("no fresh arithmetic tactic in wrapper",!/(^|\W)(?:omega|decide|by_contra)(\W|$)/m.test(si.proof));
 return {checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),total:checks.length};
};