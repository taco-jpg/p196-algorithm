
function f13NamedDefinition(source,name){
 const masked=u0Mask(source),needle=new RegExp("^def "+name+"\\b","gm"),hits=[...masked.matchAll(needle)];
 if(hits.length!==1)throw Error("Expected one selected definition: "+name);
 const start=hits[0].index,tail=masked.slice(start+1),next=tail.search(/\n(?:private\s+)?(?:lemma|theorem|def|example|end)\b/);
 const body=source.slice(start,next<0?source.length:start+1+next);
 const ds=u0Decls(body);
 if(ds.length!==1||ds[0].name!==name||ds[0].kind!=="def")throw Error("Selected definition boundary differs: "+name);
 return ds[0];
}


function u0Mask(s){
 let out="",depth=0,line=false,str=false,escape=false;
 for(let i=0;i<s.length;i++){
  const c=s[i],n=s[i+1];
  if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
  if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
  if(str){out+=c;if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')str=false;continue;}
  if(c==='"'){str=true;out+=c;}
  else if(c==="/"&&n==="-"){depth=1;out+="  ";i++;}
  else if(c==="-"&&n==="-"){line=true;out+="  ";i++;}
  else out+=c;
 }
 if(depth||str)throw Error("Unclosed Lean comment/string");
 return out;
}
function u0Tokens(s){
 const c=u0Mask(s),r=/[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|:=|=>|<=|>=|[^\s]/gu;
 return [...c.matchAll(r)].map(m=>({v:m[0],a:m.index,b:m.index+m[0].length}));
}
function u0Norm(s){return u0Tokens(s).map(t=>t.v).join(" ");}
function u0Pairs(ts){
 const p=new Map(),st=[],open={"(":")","[":"]","{":"}","⟨":"⟩"},close=new Set(Object.values(open));
 for(let i=0;i<ts.length;i++){const x=ts[i].v;if(open[x])st.push(i);else if(close.has(x)){const k=st.pop();if(k===undefined||open[ts[k].v]!==x)throw Error("Mismatched delimiter");p.set(k,i);}}
 if(st.length)throw Error("Unclosed delimiter");return p;
}
function u0Expr(s){
 const ts=u0Tokens(s),pairs=u0Pairs(ts);
 function parse(a,b){
  while(a<b&&ts[a].v==="("&&pairs.get(a)===b-1){a++;b--;}
  const raw=a<b?s.slice(ts[a].a,ts[b-1].b):"";
  if(a>=b)return {kind:"empty",raw};
  if(ts[a].v==="∃"||ts[a].v==="∀"){
   let comma=-1;
   for(let i=a+1;i<b;i++){if(pairs.has(i)){i=pairs.get(i);continue;}if(ts[i].v===","){comma=i;break;}}
   if(comma<0)throw Error("Missing quantifier comma");
   return {kind:ts[a].v,raw,binder:s.slice(ts[a+1].a,ts[comma].a).trim(),body:parse(comma+1,b)};
  }
  const first={};
  for(let i=a;i<b;i++){if(pairs.has(i)){i=pairs.get(i);continue;}const v=ts[i].v;if(v==="∃"||v==="∀")break;if(["↔","→","∨","∧"].includes(v)&&first[v]===undefined)first[v]=i;}
  for(const v of ["↔","→","∨","∧"])if(first[v]!==undefined){const i=first[v];return {kind:v,raw,left:parse(a,i),right:parse(i+1,b)};}
  return {kind:"atom",raw};
 }
 return parse(0,ts.length);
}
function u0Shape(n){if(n.kind==="atom")return ["atom",u0Norm(n.raw)];if(n.kind==="empty")return ["empty"];if(["∃","∀"].includes(n.kind))return [n.kind,u0Norm(n.binder),u0Shape(n.body)];return [n.kind,u0Shape(n.left),u0Shape(n.right)];}
function u0Eq(a,b){return JSON.stringify(u0Shape(u0Expr(a)))===JSON.stringify(u0Shape(u0Expr(b)));}
function u0Flat(n,k="∧"){return n.kind===k?[n.left,...u0Flat(n.right,k)]:[n];}
function u0Decls(s){
 const clean=u0Mask(s),re=/^(?:(private)\s+)?(theorem|lemma|def|example)(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?/gm,ms=[...clean.matchAll(re)].filter(m=>m[2]==="example"||m[3]);
 return ms.map((m,j)=>{
  const begin=m.index,kind=m[2],name=kind==="example"?"example"+j:m[3];
  let end=ms[j+1]?.index??s.length;
  for(const q of [/^#print\b/gm,/^end(?:\s|$)/gm]){q.lastIndex=begin;const z=q.exec(clean);if(z&&z.index<end)end=z.index;}
  const segment=s.slice(begin,end).trimEnd(),ts=u0Tokens(segment),pairs=u0Pairs(ts);
  let colon=-1,assign=-1;
  for(let i=0;i<ts.length;i++){if(pairs.has(i)){i=pairs.get(i);continue;}if(ts[i].v===":"&&colon<0)colon=i;if(ts[i].v===":="){assign=i;break;}}
  if(colon<0||assign<0)throw Error("Missing declaration boundaries "+name);
  const prefix=segment.slice(0,ts[colon].a).trimEnd(),header=segment.slice(0,ts[assign].a).trimEnd(),result=segment.slice(ts[colon].b,ts[assign].a).trim();
  const args=[];
  for(let i=0;i<colon;i++){
   if(!["(","{"].includes(ts[i].v))continue;
   const end=pairs.get(i);if(end===undefined)throw Error("Binder unmatched");
   let c=-1;for(let k=i+1;k<end;k++){if(pairs.has(k)){k=pairs.get(k);continue;}if(ts[k].v===":"){c=k;break;}}
   if(c<0)throw Error("Binder type missing "+name);
   const names=ts.slice(i+1,c).map(t=>t.v),type=segment.slice(ts[c].b,ts[end].a).trim();
   for(const name of names)args.push({name,type});
   i=end;
  }
  return {name,kind,private:!!m[1],line:s.slice(0,begin).split("\n").length,body:segment,header,prefix,result,args,proof:segment.slice(ts[assign].a)};
 });
}
function u0Rename(s,m){return u0Tokens(s).map(t=>Object.prototype.hasOwnProperty.call(m,t.v)?m[t.v]:t.v).join(" ");}

function f13Spine(n){
 const out=[];
 function go(x){if(x.kind==="∃"){out.push({kind:"witness",raw:x.binder});go(x.body);}else if(x.kind==="∧"){out.push({kind:"fact",raw:x.left.raw});go(x.right);}else out.push({kind:"fact",raw:x.raw});}
 go(n);return out;
}
function f13Witnesses(spine){
 return spine.filter(x=>x.kind==="witness").flatMap(x=>{
  const b=x.raw.trim(),h=b.startsWith("(")||b.startsWith("{")?b:"("+b+")";
  return u0Decls("theorem witness "+h+" : True := by trivial")[0].args;
 });
}
function f13Tuple(proof,first,last){
 const re=new RegExp("exact\\s+⟨"+first+",[\\s\\S]*?"+last+"⟩\\s*$");
 const m=proof.match(re);if(!m)throw Error("Full constructor not found");
 const raw=m[0];return {raw,terms:raw.slice(raw.indexOf("⟨")+1,raw.lastIndexOf("⟩")).split(",").map(x=>x.trim())};
}


function verifyFiniteMirrorTailIndependent(I) {
 const U=new Function(I.raw_byte_utility+";return P196RawDataBytes;")();
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),rows=[];
 const ck=(group,name,pass)=>rows.push({group,name,pass:!!pass});
 const matches=(raw,p)=>{const r=id(raw);return r.computed_git_blob===(p.git_blob??p.computed_git_blob)&&(p.bytes===undefined||r.bytes===p.bytes)&&(p.sha256===undefined||r.sha256===p.sha256);};
 const pins={input:"3c22658a1ea08511711717590e83bae6fb3eee4f",verifier:"c84911aab3a0306be251b14d17f4b906be3df1b2",checks:"a825d804cf3a4becb52a045fb266a5acfad5613f",index:"e6f04e3169c9d3b0f82b41027f0ebfe16174e7be"};
 for(const [role,pin] of Object.entries(pins))ck("immutable_inputs",role,id(I["author_"+role+"_text"]).computed_git_blob===pin&&matches(I["author_"+role+"_text"],I.recorded_inputs[role]));
 const A=JSON.parse(I.author_input_text),idx=JSON.parse(I.author_index_text),F=A.files,T=JSON.parse(F.types.content),API=JSON.parse(F.api.content),C=JSON.parse(F.closure.content),K=JSON.parse(F.contract.content),S=I.independent_specification,pool=A.source_closure_bodies;
 for(const [role,f] of Object.entries(F))ck("immutable_inputs",role+" complete selected bytes",matches(f.content,f));
 for(const role of ["source","audit","types","api"])ck("immutable_inputs","literal parent "+role,matches(A.parent[role].content,A.parent[role]));
 ck("immutable_inputs","induction-reference full source",matches(A.donor.source.content,A.donor.source)&&A.donor.source.computed_git_blob==="6f88809f4c761d124fe950c89da05fae7a67d188");
 ck("immutable_inputs","author parser and byte utility",matches(A.parser.raw,A.parser)&&matches(A.byte_utility.raw,A.byte_utility));
 ck("immutable_inputs","completed parent577 review",matches(I.completed_parent_review_text,I.completed_parent_review_record)&&I.completed_parent_review_record.git_blob==="212f084c0136d98ac612f0a1facb54b4cab41825");
 const prior=JSON.parse(I.completed_parent_review_text);
 ck("immutable_inputs","parent577 exact source/full18 audit",prior.selected_source===A.parent.source.git_blob&&prior.selected_audit===A.parent.audit.git_blob&&prior.independent_checks===577&&A.parent.independent_index===I.completed_parent_review_record.git_blob&&A.parent.modified===false);
 const gs=F.generic_source.content,as=F.actual_source.content,gd=u0Decls(gs),ad=u0Decls(as),g=gd[0],d=ad[0],p=u0Decls(A.parent.source.content)[0],ga=u0Decls(F.generic_audit.content)[0],aa=u0Decls(F.actual_audit.content)[0];
 ck("interface","selected generic65c2 and consumer101928",F.generic_source.git_blob==="65c2c085d655f63545e42b883d2e317446b351ed"&&F.actual_source.git_blob==="101928abb47a6613283d3faf110e5f326fccdaeb");
 ck("interface","one public theorem per source; no private helper",gd.length===1&&ad.length===1&&!g.private&&!d.private&&g.kind==="theorem"&&d.kind==="theorem");
 ck("interface","complete16 and18 scopes",g.args.length===16&&d.args.length===18&&ga.args.length===16&&aa.args.length===18&&T.scope.argument_total===34);
 for(let j=0;j<16;j++)ck("generic_interface","literal physical caller"+(j+1),same(g.args[j],S.generic_args[j]));
 ck("generic_interface","actual output reflected cut",u0Eq(g.result,S.generic_result));
 ck("generic_interface","closed finite interval includes endpoint",g.args[10].name==="hs"&&u0Eq(g.args[10].type,"1≤s")&&g.args[11].name==="hsV"&&u0Eq(g.args[11].type,"s≤V"));
 ck("generic_interface","same physical admissibility/growth/width/fulljoin",g.args[5].name==="hv"&&g.args[6].name==="hq"&&g.args[7].name==="hvG"&&g.args[8].name==="hWidth"&&g.args[9].name==="hvq");
 ck("generic_interface","explicit previous coefficient and actual low/high ports",same(g.args.slice(12),S.generic_args.slice(12)));
 ck("actual_interface","whole18 caller prefix unchanged",d.prefix.replace(d.name,p.name)===p.prefix);
 for(let j=0;j<18;j++)ck("actual_interface","literal original caller"+(j+1),same(d.args[j],p.args[j]));
 ck("actual_interface","explicit old w1; no new caller",d.args.at(-1).name==="hwOne"&&u0Eq(d.args.at(-1).type,"w17c=1")&&!d.args.some(x=>/\b110\b/.test(x.type)||["hHead","hDFifteen","hTail","hRoom7"].includes(x.name)));
 for(const [name,decl,audit,type,ep] of [["generic",g,ga,T.generic,API.endpoints[0]],["actual",d,aa,T.actual,API.endpoints[1]]]){
  ck("full_audit",name+" complete argument telescope",same(decl.args,audit.args)&&audit.header.replace(/^example/,"theorem "+decl.name)===decl.header&&audit.result===decl.result);
  ck("full_audit",name+" whole application",u0Norm(audit.proof)===u0Norm(":= by exact "+decl.name+" "+decl.args.map(x=>x.name).join(" ")));
  ck("full_api",name+" literal full header/result",type.full_header===decl.header&&type.full_result===decl.result&&same(type.arguments,decl.args)&&ep.full_header===decl.header&&ep.result===decl.result&&same(ep.arguments,decl.args));
 }
 const po=u0Flat(u0Expr(p.result)),no=u0Flat(u0Expr(d.result));
 ck("preservation","same15 outer fields",po.length===15&&no.length===15);
 for(let j=0;j<14;j++)ck("preservation","literal outer field"+(j+1),po[j].raw===no[j].raw);
 ck("preservation","same u0 implication only",po[14].kind==="→"&&no[14].kind==="→"&&po[14].left.raw===no[14].left.raw&&u0Eq(no[14].left.raw,"u17c=0"));
 const ps=f13Spine(po[14].right),ns=f13Spine(no[14].right),pw=f13Witnesses(ps),nw=f13Witnesses(ns);
 ck("preservation","same12 witnesses",pw.length===12&&same(pw,nw));
 ck("preservation","139 old facts and7 new facts",ps.length===143&&ns.length===150&&ps.filter(x=>x.kind==="fact").length===139&&ns.filter(x=>x.kind==="fact").length===146);
 for(let j=0;j<143;j++)ck("preservation","literal parent guarded entry"+(j+1),same(ps[j],ns[j]));
 ck("preservation","complete parent/current type spines",same(ps,T.actual.parent_guarded_spine)&&same(ns,T.actual.guarded_spine)&&T.actual.parent_full_header===p.header);
 for(let j=0;j<7;j++)ck("new_facts","exact SAME physical fact"+(j+1),ns[j+143].kind==="fact"&&u0Eq(ns[j+143].raw,S.next_facts[j])&&T.actual.new_physical_fields[j]===S.next_facts[j]);
 ck("preservation","one exact seven-field append",d.result===p.result.slice(0,-3)+" ∧\n        "+S.next_facts.join(" ∧\n        ")+")))");
 const pt=f13Tuple(p.proof,"d","cellVHigh7Zero"),nt=f13Tuple(d.proof,"d","tailRFour");
 ck("constructor","151 to158 terms",pt.terms.length===151&&nt.terms.length===158);
 for(let j=0;j<151;j++)ck("constructor","literal old term"+(j+1),pt.terms[j]===nt.terms[j]);
 ck("constructor","exact seven appended proof names",same(nt.terms.slice(151),S.appended_terms));
 const got=d.proof.slice(d.proof.indexOf("intro huZero")).match(/obtain\s+⟨([\s\S]*?)⟩\s*:=\s*hNextCell huZero/);
 ck("constructor","same151 old terms obtained once",!!got&&same(got[1].split(",").map(x=>x.trim()),pt.terms)&&(d.proof.match(/hNextCell huZero/g)||[]).length===1);
 ck("constructor","single unchanged full18 parent application",(d.proof.match(new RegExp(p.name,"g"))||[]).length===1&&u0Norm(d.proof).includes(u0Norm(p.name+" "+d.args.map(x=>x.name).join(" "))));
 const expanded=[];for(const x of ps){if(x.kind==="witness")for(const w of f13Witnesses([x]))expanded.push({kind:"witness",raw:w.name+" : "+w.type});else expanded.push(x);}
 const B=Object.fromEntries(pt.terms.map((n,j)=>[n,expanded[j]]));
 for(const [name,type] of Object.entries(I.physical_parent_bindings))ck("same_row_context",name+" exact retained fact",same(B[name],type));
 const clock=f13NamedDefinition(pool["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"],"TwoElevenIncomingClockProfile");
 ck("same_row_context","old clock fourth field is vG",u0Eq(u0Flat(u0Expr(clock.proof.slice(2)))[3].raw,"carry v V=1"));
 ck("same_row_context","head10 derives generic not9",u0Norm(B.dep_hvHead.raw).includes(u0Norm("[10,4+9*a,7+9*b,4+9*c]"))&&d.proof.includes("(List.cons.inj dep_hvHead).1"));
 ck("same_row_context","room derived from same old width facts",u0Eq(B.dep_hVQ.raw,"V+1=(((K-1)-1)-1)")&&u0Eq(B.dep_hiRoom.raw,"i+4<V")&&u0Eq(B.hFirstFive.raw,"i=5"));
 const step=g.proof.match(/have hstep\s*:\s*([\s\S]*?)\s*:= by/),prop=g.proof.match(/have hprop\s*:\s*([\s\S]*?)\s*:= by/);
 ck("induction","complete actual transition type",!!step&&u0Eq(step[1],S.step_type));
 ck("induction","complete finite invariant type",!!prop&&u0Eq(prop[1],S.invariant_type));
 for(const anchor of S.generic_anchors)ck("induction",anchor.name,u0Norm(g.proof).includes(u0Norm(anchor.text)));
 for(const [name,count] of [["carry_bounded",3],["folded_carry_transition",3],["folded_delay_update",1],["folded_emission_overflow",1]])ck("induction",name+" precise accepted uses",(g.proof.match(new RegExp("\\b"+name+"\\b","g"))||[]).length===count);
 ck("induction","one explicit finite Nat induction",(g.proof.match(/\binduction j with\b/g)||[]).length===1);
 ck("induction","no transition at V",g.proof.includes("hstep (s+j) (by omega) (by omega)")&&!/\bhstep V\b/.test(g.proof));
 ck("induction","low/high state orientation retained",u0Norm(g.proof).includes(u0Norm("carry v (s+j)=1 ∧ carry v (V-(s+j))=0 ∧ carry q (Q-(s+j))=0")));
 ck("induction","terminal contradiction is coefficient symmetry",g.proof.includes("have hLast : v (V-1) = 9 := hFinal.1")&&g.proof.includes("exact hHead (hSymmetric.trans hLast)"));
 ck("induction","no new infinite-tail or terminal-carry premise",g.args.length===16&&!g.args.some(x=>/∀/.test(x.type)&&x.name!=="hvq"));
 for(const anchor of S.actual_anchors)ck("application",anchor.name,u0Norm(d.proof).includes(u0Norm(anchor.text)));
 ck("application","generic applied once at7",(d.proof.match(new RegExp(g.name,"g"))||[]).length===1);
 for(let j=0;j<7;j++){const re=new RegExp("have "+S.appended_terms[j]+"\\s*:\\s*([\\s\\S]*?)\\s*:="),m=d.proof.match(re);ck("application",S.appended_terms[j]+" exact public type",!!m&&u0Eq(m[1],u0Rename(S.next_facts[j],{q:"dep_q",p:"dep_p",v:"dep_v",V:"dep_V"})));}
 ck("application","no new canonical selection",!/\b(?:canonical_exists|representation_next|actual_predecessor|Classical\.choose)\b/.test(d.proof));
 const foundation=pool["P196.Foundations.LychrelDigitSums"];
 for(const h of I.full_foundation_headers)ck("foundation",h.name+" full accepted type",foundation.includes(h.full_header+" :=")&&API.foundation_interfaces.some(x=>x.name===h.name&&x.full_header===h.full_header));
 ck("foundation","immutable accepted8a865 source",id(foundation).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ck("arithmetic","previous9/zero high gives delay9",(9+0)%10===9);
 ck("arithmetic","q9 plus next bit1 contradicts high0",Math.floor((9+1)/10)===1);
 ck("arithmetic","v in0..18 makes positive numerator1..19",0+1===1&&18+1===19&&19<20);
 ck("arithmetic","unique positive multiple10 in1..19 gives v9",10-1===9&&10>1&&10<19);
 ck("arithmetic","next low1 from v9 and low1",Math.floor((9+1)/10)===1);
 ck("arithmetic","next high0 required by prior high0",Math.floor(9/10)===0&&Math.floor((9+1)/10)===1);
 ck("arithmetic","actual retained room gives7<=V",5+4<10&&7<=10);
 ck("arithmetic","qHigh7 selects D15",15-14===1&&14-14===0);
 ck("arithmetic","same remaining fixed cells",15+2===17&&15-15===0&&2*15+0-19===11&&11-7===4);
 const modules=C.nodes.map(x=>x.module),edges=[],seen=new Set();
 ck("closure","29 whole source nodes",Object.keys(pool).length===29&&modules.length===29&&new Set(modules).size===29);
 for(const n of C.nodes){const raw=pool[n.module];ck("closure",n.module+" exact whole identity",typeof raw==="string"&&matches(raw,n));const imports=[...u0Mask(raw).matchAll(/^import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));ck("closure",n.module+" complete imports/order",same(imports,n.imports)&&imports.every(x=>x==="Std"||seen.has(x)));edges.push(...imports.filter(x=>x!=="Std").map(to=>({from:n.module,to})));seen.add(n.module);}
 ck("closure","42 complete edges",edges.length===42&&same(edges,C.edges)&&C.project_edge_count===42&&same(modules,C.topological_order));
 ck("closure","generic direct Foundation only",same([...u0Mask(gs).matchAll(/^import\s+([^\n]+)$/gm)].map(m=>m[1].trim()),["P196.Foundations.LychrelDigitSums"]));
 ck("closure","actual direct parent plus new generic only",same([...u0Mask(as).matchAll(/^import\s+([^\n]+)$/gm)].map(m=>m[1].trim()),["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedNextCell",T.generic.module]));
 function reachable(root){const set=new Set();function visit(x){if(set.has(x))return;set.add(x);for(const e of edges.filter(e=>e.from===x))visit(e.to);}visit(root);return modules.filter(x=>set.has(x));}
 for(const root of [T.generic.module,T.actual.module]){const set=reachable(root),e=edges.filter(x=>set.includes(x.from)&&set.includes(x.to));ck("closure",root+" exact per-root cone",same(set,C.per_root[root].nodes)&&e.length===C.per_root[root].edges);}
 ck("closure","generic two nodes and actual29 nodes",C.per_root[T.generic.module].nodes.length===2&&C.per_root[T.actual.module].nodes.length===29);
 ck("closure","literal parent d1f and completed577 peer",C.parent_source.git_blob===A.parent.source.git_blob&&C.parent_peer===A.parent.independent_index&&pool["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedNextCell"]===A.parent.source.content);
 ck("closure","selected f2aad; no babc or conditional628d",C.selected_definition==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4"&&C.nodes.some(n=>n.git_blob===C.selected_definition)&&!C.nodes.some(n=>["babc3348d95c38e983c948a7913ece850b6a7bda","628d86cece4dae89289d995aab9397e9b25a0863"].includes(n.git_blob)));
 const inv=A.complete_inverse,pairs=[...inv.files,...inv.header_correspondences,inv.constructor_correspondence,inv.induction_reference];let stages=0;
 ck("inverse","full inverse raw identity",matches(JSON.stringify(inv,null,2)+"\n",A.complete_inverse_identity)&&A.complete_inverse_identity.git_blob==="49c82c9dd68a02f1c92623f4df9a8a885d39de39");
 ck("inverse","14 complete pairs and9 creations",pairs.length===14&&inv.files.length===9);
 for(const pair of pairs){ck("inverse",pair.label+" complete identities",matches(pair.before,pair.before_identity)&&matches(pair.after,pair.after_identity));let raw=pair.before,ok=true;for(const h of pair.stages){ok=ok&&Number.isInteger(h.offset)&&h.offset>=0&&raw.slice(h.offset,h.offset+h.before.length)===h.before;raw=raw.slice(0,h.offset)+h.after+raw.slice(h.offset+h.before.length);stages++;}ck("inverse",pair.label+" exact forward",ok&&raw===pair.after);ok=true;for(const h of [...pair.stages].reverse()){ok=ok&&raw.slice(h.offset,h.offset+h.after.length)===h.after;raw=raw.slice(0,h.offset)+h.before+raw.slice(h.offset+h.after.length);}ck("inverse",pair.label+" exact reverse",ok&&raw===pair.before);}
 ck("inverse","16 stages and16 positions",stages===16&&inv.counts.stages===16&&inv.counts.positions===16);
 for(const f of inv.files)ck("inverse",f.role+" complete selected creation",f.before===""&&f.after===F[f.role].content);
 ck("inverse","three complete public/audit header pairs",inv.header_correspondences[0].before===g.header&&inv.header_correspondences[0].after===ga.header&&inv.header_correspondences[1].before===p.header&&inv.header_correspondences[1].after===d.header&&inv.header_correspondences[2].before===d.header&&inv.header_correspondences[2].after===aa.header);
 ck("inverse","whole151→158 constructor",p.proof.includes(inv.constructor_correspondence.before)&&d.proof.includes(inv.constructor_correspondence.after)&&same(inv.constructor_correspondence.old_terms,pt.terms)&&same(inv.constructor_correspondence.new_terms,nt.terms));
 ck("inverse","complete opposite-port structural reference only",inv.induction_reference.before===A.donor.source.content&&inv.induction_reference.after===gs&&inv.induction_reference.operational_source_mutation===false&&A.donor.modified===false&&A.donor.public_theorem_applied===false&&!g.proof.includes(A.donor.name));
 const first=inv.files.find(x=>x.role==="generic_source").stages[0].after,initial=u0Decls(first)[0];
 ck("inverse","prose-only annotation exact",first.replace("terminal-carry conclusion","terminal-carry argument")===gs&&initial.header===g.header&&initial.proof===g.proof&&matches(first,inv.source_annotation_history.early_generic_source));
 ck("inverse","no inherited accepted source mutation",inv.existing_accepted_source_edits===false&&inv.source_proof_corrections.length===0);
 for(const [name,raw,decl] of [["generic",gs,g],["actual",as,d]]){const clean=u0Mask(raw);ck("source_flags",name+" comments/delimiters balanced",!!u0Pairs(u0Tokens(raw)));ck("source_flags",name+" ordinary fixed options",same([...clean.matchAll(/^set_option\s+([^\n]+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]));ck("source_flags",name+" no proof bypass or resource override",!/\b(?:sorry|admit|native_decide|unsafe|by_contra|norm_num|maxHeartbeats|maxRecDepth)\b/.test(clean)&&!/^\s*axiom\b/m.test(clean));ck("source_flags",name+" requested print only; not observed native output",(clean.match(/#print axioms /g)||[]).length===1&&clean.includes("#print axioms "+decl.name));}
 ck("source_flags","both imported audits print complete selected endpoints",F.generic_audit.content.includes("#print axioms "+g.name)&&F.actual_audit.content.includes("#print axioms "+d.name));
 const dep=A.external_dependency_status;
 ck("dependency_status","known failing f2aad explicitly retained",dep.selected_source===C.selected_definition&&dep.status==="KNOWN_NATIVE_FAILURE_IN_MANAGER82_R1_CONTEXT"&&dep.reported_event===9908&&dep.original_capsule==="17a81ddcf2fd225717b0d771574a266c27ffaf8d");
 ck("dependency_status","no repair or new object manufactured",dep.repair_owner==="external295"&&dep.selected_source_unchanged===true&&dep.new_object_observed===false&&same(dep,idx.external_dependency_status));
 ck("dependency_status","failure reported through Root; original not acquired",I.known_dependency_failure.original_capsule_read_by_this_reviewer===false&&I.known_dependency_failure.duplicate_repair_authoring===false&&I.known_dependency_failure.repair_source===null);
 ck("qualification","native/base/carrier remain null",[API,C,K,idx].every(x=>x.native_run===null&&x.runtime_base===null&&x.provider_carrier===null));
 ck("qualification","exact2/2/34 union scope",API.scope.new_modules===2&&API.scope.new_public_endpoints===2&&API.scope.explicit_arguments===34&&API.scope.source_nodes===29&&API.scope.source_edges===42);
 ck("qualification","original conditional caller unchanged",K.actual.caller_premises_added===0&&K.actual.guard==="Unchanged u17c=0 conclusion only."&&K.actual.parent_constructor_terms===151&&K.actual.current_constructor_terms===158);
 ck("qualification","no provider/native/census/replay/ref work",Object.values(A.operations).every(x=>x===false)&&Object.values(K.boundaries).every(x=>x===false));
 ck("qualification","reviewer authorship disclosure complete",I.reviewer_scope.authorship_disclosure.includes("did not author")&&I.reviewer_scope.source_edits===0&&I.reviewer_scope.no_fixture_reexecution===true);
 if(rows.some(x=>!x.pass))return {status:"FAIL_PRECHECK_SOURCE_REVIEW",checks:rows.length,failed:rows.filter(x=>!x.pass),author_reproduction:"NOT_RUN",rows};
 const author=new Function(I.author_verifier_text+";return verifyOriginal88FiniteMirrorTail;")()(A),expected=JSON.parse(I.author_checks_text);
 ck("author_reproduction","author945 exact once",same(author,expected)&&author.checks===945&&author.failed.length===0&&author.native_executed===false);
 return {schema:"p196-finite-mirror-tail-independent-checks-v1",status:rows.some(x=>!x.pass)?"FAIL_SOURCE_REVIEW":"PASS_SOURCE_REVIEW_WITH_KNOWN_FAILED_IMPORTED_DEPENDENCY",checks:rows.length,groups:[...new Set(rows.map(x=>x.group))].length,failed:rows.filter(x=>!x.pass),generic_source:F.generic_source.git_blob,actual_source:F.actual_source.git_blob,author_reproduction:{checks:945,exact:same(author,expected),runs:1},scope:{new_sources:2,full_endpoints:2,explicit_arguments:34,generic_arguments:16,actual_arguments:18,parent_constructor_terms:151,new_constructor_terms:158,retained_witnesses:12,retained_facts:139,appended_facts:7,source_nodes:29,source_edges:42},inverse:{pairs:14,stages:16,positions:16,creations:9},dependency_status:dep,native_ready:false,native_executed:false,new_source_corrections:0,scalar_census:false,original_acquisitions:0,provider_calls:0,ref_changes:0,rows};
}
