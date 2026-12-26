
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


function verifyOriginal88NextCellIndependent(I) {
 const U=new Function(I.raw_byte_utility+";return P196RawDataBytes;")();
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b), rows=[];
 const ck=(group,name,pass)=>rows.push({group,name,pass:!!pass});
 const matches=(raw,pin)=>{const r=id(raw);return r.computed_git_blob===(pin.git_blob??pin.computed_git_blob)&&(pin.bytes===undefined||r.bytes===pin.bytes)&&(pin.sha256===undefined||r.sha256===pin.sha256);};
 const fixed={input:"8d6d6b1ea13223dc1aee33e850529ae7eb6fba6c",verifier:"0846793ef1ae481f7d174e76804c0b176519d64e",checks:"2ea38e219fd172b44b478fd3d2077d9160d47a91",index:"d57b2732abd7972a49be81a4d9fa4be450256aa5"};
 for(const [k,sha] of Object.entries(fixed))ck("immutable_inputs",k,id(I["author_"+k+"_text"]).computed_git_blob===sha&&matches(I["author_"+k+"_text"],I.recorded_inputs[k]));
 const A=JSON.parse(I.author_input_text),index=JSON.parse(I.author_index_text),F=A.files;
 const types=JSON.parse(F.types.content),api=JSON.parse(F.api.content),closure=JSON.parse(F.closure.content),contract=JSON.parse(F.contract.content);
 for(const [k,f] of Object.entries(F))ck("immutable_inputs","selected "+k,matches(f.content,f));
 for(const k of ["source","audit","types","api"])ck("immutable_inputs","unchanged parent "+k,matches(A.parent[k].content,A.parent[k]));
 ck("immutable_inputs","author parser identity",matches(A.parser.raw,A.parser));
 ck("immutable_inputs","author byte utility identity",matches(A.byte_utility.raw,A.byte_utility));
 ck("immutable_inputs","independent completed parent476 index",matches(I.parent_review_text,I.parent_review_record)&&I.parent_review_record.git_blob==="d5bcfaad90cdb47a2bf6add3849f4c397a57fa04");
 const parentReview=JSON.parse(I.parent_review_text);
 ck("immutable_inputs","parent476 source and audit unchanged",parentReview.selected_source===A.parent.source.git_blob&&parentReview.selected_audit===A.parent.audit.git_blob&&parentReview.independent_checks===476&&parentReview.native_executed===false);
 const source=F.source.content,audit=F.audit.content,ds=u0Decls(source);
 const d=ds.find(x=>x.name==="original88_retained_donor_next_cell_of_first_bit_zero");
 const p=u0Decls(A.parent.source.content).find(x=>x.name==="original88_retained_donor_sixth_parameter_one_of_first_bit_zero");
 const examples=u0Decls(audit),a=examples[0];
 ck("interface","one public18 and no private declaration",ds.length===1&&!d.private&&d.args.length===18);
 ck("interface","exact selected source and full audit",F.source.git_blob==="d1f140f1034e85047d3d9d053500c12c9b85b035"&&F.audit.git_blob==="2386d9f8d922865a02efd065d8585828d7f8c94e");
 ck("interface","immutable82091 parent; author-time peer null preserved",A.parent.source.git_blob==="82091ca43fcf6ff6f4a08db3e18467c4bac57de7"&&A.parent.modified===false&&A.parent.independent_index===null);
 ck("interface","whole caller prefix unchanged",d.prefix.replace(d.name,p.name)===p.prefix);
 const names=["t","K","e13","f13","u17c","v17c","w17c","H17c","x13","p14c","q15c","r16c","a17c","hK","hRows","he","hPrefix","hwOne"];
 ck("interface","exact18 caller order",same(d.args.map(x=>x.name),names));
 for(let j=0;j<18;j++)ck("interface","literal caller"+(j+1),same(d.args[j],p.args[j]));
 ck("interface","original width premise retained",u0Eq(d.args[13].type,"28≤K"));
 ck("interface","explicit w1 assumption retained",d.args[17].name==="hwOne"&&u0Eq(d.args[17].type,"w17c=1"));
 ck("interface","no new age110/forward-row/next-cell premise",!d.args.some(x=>/\b110\b/.test(x.type)||["hr","hD6","cellDAlternatives","cellVRoom"].includes(x.name)));
 ck("interface","one complete imported example",examples.length===1&&a.args.length===18);
 ck("interface","full audit telescope and conclusion",same(a.args,d.args)&&a.result===d.result&&a.header.replace(/^example/,"theorem "+d.name)===d.header);
 ck("interface","complete18 application",u0Norm(a.proof)===u0Norm(":= by exact "+d.name+" "+names.join(" ")));
 ck("interface","full selected API and types",types.full_header===d.header&&types.full_result===d.result&&same(types.arguments,d.args)&&api.endpoints.length===1&&api.endpoints[0].full_header===d.header&&api.endpoints[0].result===d.result&&same(api.endpoints[0].arguments,d.args));
 ck("interface","complete literal parent interface",types.parent_full_header===p.header&&api.public_parent.full_header===p.header&&api.public_parent.explicit_arguments===18);
 const po=u0Flat(u0Expr(p.result)),no=u0Flat(u0Expr(d.result));
 ck("preservation","fifteen outer clauses",po.length===15&&no.length===15);
 for(let j=0;j<14;j++)ck("preservation","literal outer clause"+(j+1),po[j].raw===no[j].raw);
 ck("preservation","same u0 conditional",po[14].kind==="→"&&no[14].kind==="→"&&po[14].left.raw===no[14].left.raw&&u0Eq(no[14].left.raw,"u17c=0"));
 const ps=f13Spine(po[14].right),ns=f13Spine(no[14].right),pw=f13Witnesses(ps),nw=f13Witnesses(ns);
 ck("preservation","same12 existential witnesses",same(pw,nw)&&pw.length===12&&same(nw.map(x=>x.name),["d","p","e","f","q","v","V","a","b","c","h","i"]));
 ck("preservation","110 old and29 new facts",ps.length===114&&ns.length===143&&ps.filter(x=>x.kind==="fact").length===110&&ns.filter(x=>x.kind==="fact").length===139);
 for(let j=0;j<114;j++)ck("preservation","literal guarded spine"+(j+1),same(ps[j],ns[j]));
 ck("preservation","types record both whole spines",same(ps,types.parent_guarded_spine)&&same(ns,types.guarded_spine));
 const extra=I.expected_new_physical_fields;
 ck("new_facts","exact29 independently specified fields",extra.length===29&&types.new_physical_fields.length===29);
 for(let j=0;j<29;j++)ck("new_facts","physical result"+(j+1),ns[j+114].kind==="fact"&&u0Eq(ns[j+114].raw,extra[j])&&types.new_physical_fields[j]===extra[j]);
 ck("preservation","whole result is exact append",p.result.endsWith(")))")&&d.result===p.result.slice(0,-3)+" ∧\n        "+extra.join(" ∧\n        ")+")))");
 const pt=f13Tuple(p.proof,"d","exitFOne"),nt=f13Tuple(d.proof,"d","cellVHigh7Zero");
 ck("constructor","122 to151 terms",pt.terms.length===122&&nt.terms.length===151);
 for(let j=0;j<122;j++)ck("constructor","literal retained term"+(j+1),pt.terms[j]===nt.terms[j]);
 ck("constructor","exact29 appended proof names",same(nt.terms.slice(122),I.expected_appended_constructor_names));
 const got=d.proof.slice(d.proof.indexOf("  intro huZero")).match(/obtain\s+⟨([\s\S]*?)⟩\s*:=\s*hSixthOne huZero/);
 ck("constructor","same122 obtained once under u0",!!got&&same(got[1].split(",").map(x=>x.trim()),pt.terms)&&(d.proof.match(/hSixthOne huZero/g)||[]).length===1);
 ck("constructor","single whole18 parent call",(d.proof.match(new RegExp(p.name,"g"))||[]).length===1&&u0Norm(d.proof).includes(u0Norm(p.name+" "+names.join(" "))));
 const expanded=[];for(const x of ps){if(x.kind==="witness")for(const w of f13Witnesses([x]))expanded.push({kind:"witness",raw:w.name+" : "+w.type});else expanded.push(x);}
 const binding=Object.fromEntries(pt.terms.map((n,j)=>[n,expanded[j]]));
 for(const [n,t] of Object.entries(I.physical_parent_bindings))ck("physical_context",n+" exact SAME retained fact",same(binding[n],t));
 for(let j=0;j<29;j++){
  const n=I.expected_appended_constructor_names[j];if(n==="cellVLow6")continue;
  const re=new RegExp("have "+n+"\\s*:\\s*([\\s\\S]*?)\\s*:="),m=d.proof.match(re);
  ck("physical_context",n+" public formula and local proof type",!!m&&u0Eq(m[1],u0Rename(extra[j],{q:"dep_q",p:"dep_p",v:"dep_v",V:"dep_V"})));
 }
 const pool=A.source_closure_bodies,foundation=pool["P196.Foundations.LychrelDigitSums"];
 const donor=f13NamedDefinition(pool["P196Research82.Source35OriginalRowIdentification"],"DonorNongrowingRows");
 const donorFields=u0Flat(u0Expr(donor.proof.slice(donor.proof.indexOf(":=")+2)));
 const donorGot=d.proof.match(/obtain\s+⟨(cellP14Can[\s\S]*?)⟩\s*:=\s*cellRowsCopy/);
 const donorNames=donorGot?donorGot[1].split(",").map(x=>x.trim()):[];
 ck("donor","all38 unchanged donor fields extracted",donorFields.length===38&&donorNames.length===38&&d.proof.includes("have cellRowsCopy := hRowsOld"));
 const donorExpected={cellP14Can:"Canonical (orbit 196 (t-14)) p14c ((K-1)-1)",cellP14NG:"carry (columnSum p14c ((K-1)-1)) ((K-1)-1)=0",cellQ15Can:"Canonical (orbit 196 (t-15)) q15c ((K-1)-1)",cellQ15NG:"carry (columnSum q15c ((K-1)-1)) ((K-1)-1)=0",cellR16Can:"Canonical (orbit 196 (t-16)) r16c ((K-1)-1)",cellR16NG:"carry (columnSum r16c ((K-1)-1)) ((K-1)-1)=0",cellA17Can:"Canonical (orbit 196 (t-17)) a17c (((K-1)-1)-1)",cellA17G:"carry (columnSum a17c (((K-1)-1)-1)) (((K-1)-1)-1)=1"};
 const donorMap={T:"t",L:"((K-1)-1)",q:"x13",z:"p14c",dy:"q15c",dx:"r16c",a:"a17c",u:"u17c",v:"v17c",w:"w17c",H:"H17c"};
 for(const [n,want] of Object.entries(donorExpected)){const j=donorNames.indexOf(n);ck("donor",n+" exact canonical time or clock",j>=0&&u0Eq(u0Rename(donorFields[j].raw,donorMap),want));}
 const donorJoins={cellR16Columns:"∀ i, i < ((K-1)-1) → nextColumns (columnSum r16c ((K-1)-1)) ((K-1)-1) i = columnSum q15c ((K-1)-1) i",cellQ15Columns:"∀ i, i < ((K-1)-1) → nextColumns (columnSum q15c ((K-1)-1)) ((K-1)-1) i = columnSum p14c ((K-1)-1) i",cellA17Columns:"∀ i, i < ((K-1)-1) → nextColumns (columnSum a17c (((K-1)-1)-1)) (((K-1)-1)-1) i = columnSum r16c ((K-1)-1) i"};
 for(const [n,want] of Object.entries(donorJoins)){const j=donorNames.indexOf(n);ck("donor",n+" exact full physical join",j>=0&&u0Eq(u0Rename(donorFields[j].raw,donorMap),want));}
 ck("donor","four actual canonical-admissible applications",(d.proof.match(/NormalizationBridge\.canonical_admissible/g)||[]).length===4);
 const profile=f13NamedDefinition(pool["P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"],"FirstDepartureProfile");
 const profRaw=profile.proof.slice(profile.proof.indexOf("14 ≤ v i"));
 const prof=u0Flat(u0Expr(profRaw));
 ck("physical_context","sixth profile field is genuine oldest low carry",prof.length===11&&u0Eq(prof[5].raw,"carry v (i+1)=1"));
 const clock=f13NamedDefinition(pool["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"],"TwoElevenIncomingClockProfile");
 const clocks=u0Flat(u0Expr(clock.proof.slice(2)));
 ck("physical_context","fourth old clock field is actual overflow",u0Eq(clocks[3].raw,"carry v V=1"));
 ck("physical_context","relevant original and earlier q/p rows remain distinct",binding.hAlphaZero.raw.includes("r16c")&&binding.hBetaZero.raw.includes("q15c")&&binding.exitPFormula.raw.includes("columnSum p ")&&binding.exitPFormula.raw.includes("columnSum q "));
 for(const x of I.proof_anchors)ck("proof_steps",x.name,u0Norm(d.proof).includes(u0Norm(x.text)));
 for(const [n,c] of [["next_column_no_overflow",3],["folded_delay_update",2],["folded_emission_overflow",2],["folded_carry_transition",5],["carry_bounded",10]])ck("proof_steps",n+" actual call count",(d.proof.match(new RegExp("\\b"+n+"\\b","g"))||[]).length===c);
 ck("proof_steps","all5 exact reflected-index normalizations",["cellLIndex6","cellWIndex6","cellWIndex5","cellVIndex6","cellVIndex5"].every(n=>new RegExp("have "+n+"\\s*:").test(d.proof)));
 ck("proof_steps","no new canonical existential choice",!/\b(?:canonical_exists|representation_next|actual_predecessor|Classical\.choose)\b/.test(d.proof));
 ck("proof_steps","preserved profile and clock copies before obtains",d.proof.indexOf("have cellProfileCopy := dep_hProfile")<d.proof.indexOf("rcases cellProfileCopy")&&d.proof.indexOf("have cellClockCopy := dep_hclock")<d.proof.indexOf("rcases cellClockCopy"));
 for(const h of api.foundation_interfaces)ck("foundation",h.name+" exact accepted full declaration",foundation.includes(h.full_header+" :="));
 ck("foundation","six specific accepted interfaces",same(api.foundation_interfaces.map(x=>x.name),["canonical_admissible","folded_carry_transition","carry_bounded","folded_delay_update","folded_emission_overflow","next_column_no_overflow"])&&closure.nodes.find(n=>n.module==="P196.Foundations.LychrelDigitSums").git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ck("arithmetic","R lower2 from actual T lower9",2*(2*1+1)+1<9);
 ck("arithmetic","R upper4 from actual S upper9",2*5>9);
 ck("arithmetic","A9 with high6 zero misses R lower2",(9+1)%10+1===1);
 ck("arithmetic","A7 through8 exceed R upper4",((7+1)%10+1)>4&&((8+1)%10+1)>4);
 ck("arithmetic","A12 boundary exceeds R upper4",(12+1)%10+1+1>4);
 ck("arithmetic","A9..11 with high6 one gives R2..4",(9+1)%10+2===2&&(11+1)%10+2===4);
 ck("arithmetic","D lower14 and upper15 exact mass",2*13+1<9+19&&2*16>11+19);
 ck("arithmetic","Q9 impossible in retained mass",2*9===18&&2*18>15+19);
 ck("arithmetic","two D/P and actual high-cut correlations",2*16+1===14+19&&2*17+0===15+19&&16-2*8===0&&17-2*8===1);
 ck("arithmetic","D15 forces highD7 zero",2*15===11+19&&2*15+1>11+19);
 ck("arithmetic","A9 forces reflected high7 one",Math.floor(9/10)===0&&Math.floor((9+1)/10)===1);
 ck("arithmetic","oldest delayed18 gives8 or9",18%10===8&&19%10===9);
 ck("arithmetic","oldest remainder zero in1..19 selects10",(9+1)%10===0&&19<20);
 ck("arithmetic","oldest reflected9 cuts and low cut",Math.floor(9/10)===0&&Math.floor((9+1)/10)===1);
 ck("arithmetic","original width and oldest room suffice",((28-1)-1)-1>7&&5+4+1>7);
 const graphEdges=[],seen=new Set(),modules=closure.nodes.map(n=>n.module);
 ck("closure","27 whole source bodies",Object.keys(pool).length===27&&modules.length===27&&new Set(modules).size===27);
 for(const node of closure.nodes){
  const body=pool[node.module];ck("closure",node.module+" full identity",typeof body==="string"&&matches(body,node));
  const imports=[...u0Mask(body).matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  ck("closure",node.module+" exact imports and dependency order",same(imports,node.imports)&&imports.every(m=>m==="Std"||seen.has(m)));
  graphEdges.push(...imports.filter(m=>m!=="Std").map(to=>({from:node.module,to})));seen.add(node.module);
 }
 ck("closure","39 exact selected project edges",graphEdges.length===39&&same(graphEdges,closure.edges)&&closure.project_edge_count===39);
 ck("closure","complete topological order and root",same(modules,closure.topological_order)&&closure.root===types.module&&pool[types.module]===source);
 ck("closure","selected f2aad only; babc history not imported",closure.selected_definition==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4"&&closure.nodes.find(n=>n.module==="P196Research82.Source35OriginalRowIdentification").git_blob===closure.selected_definition&&!closure.nodes.some(n=>n.git_blob==="babc3348d95c38e983c948a7913ece850b6a7bda"));
 ck("closure","one direct immutable82091 import",same([...u0Mask(source).matchAll(/^import\s+([^\n]+)$/gm)].map(m=>m[1].trim()),["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthOne"])&&closure.parent_source.git_blob===A.parent.source.git_blob&&closure.parent_peer===null);
 ck("closure","entire parent source body literal",pool["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthOne"]===A.parent.source.content);
 const inv=A.complete_inverse,pairs=[...inv.files,...inv.header_correspondences,inv.constructor_correspondence];let stages=0;
 ck("inverse","complete inverse exact bytes",matches(JSON.stringify(inv,null,2)+"\n",A.complete_inverse_identity)&&A.complete_inverse_identity.git_blob==="b7cf7ac6b43f810ef058fa1c2b8c77f14b3fa484");
 ck("inverse","10 complete pairs and7 creations",pairs.length===10&&inv.files.length===7);
 for(const pair of pairs){
  ck("inverse",pair.label+" complete boundary identities",matches(pair.before,pair.before_identity)&&matches(pair.after,pair.after_identity));
  let current=pair.before,forward=true;
  for(const s of pair.stages){forward=forward&&Number.isInteger(s.offset)&&s.offset>=0&&current.slice(s.offset,s.offset+s.before.length)===s.before;current=current.slice(0,s.offset)+s.after+current.slice(s.offset+s.before.length);stages++;}
  ck("inverse",pair.label+" exact forward",forward&&current===pair.after);
  let reverse=true;for(const s of [...pair.stages].reverse()){reverse=reverse&&current.slice(s.offset,s.offset+s.after.length)===s.after;current=current.slice(0,s.offset)+s.before+current.slice(s.offset+s.after.length);}
  ck("inverse",pair.label+" exact reverse",reverse&&current===pair.before);
 }
 ck("inverse","12 stages and12 positions",stages===12&&inv.counts.stages===12&&inv.counts.positions===12);
 for(const x of inv.files)ck("inverse",x.role+" full selected creation",x.before===""&&x.after===F[x.role].content);
 ck("inverse","whole source and audit headers",inv.header_correspondences[0].before===p.header&&inv.header_correspondences[0].after===d.header&&inv.header_correspondences[1].before===d.header&&inv.header_correspondences[1].after===a.header);
 ck("inverse","whole122 to151 constructor",p.proof.includes(inv.constructor_correspondence.before)&&d.proof.includes(inv.constructor_correspondence.after)&&same(inv.constructor_correspondence.old_terms,pt.terms)&&same(inv.constructor_correspondence.new_terms,nt.terms));
 const sf=inv.files.find(x=>x.role==="source"),early=sf.stages[0].after,ed=u0Decls(early)[0],history=inv.source_annotation_history;
 ck("inverse","one later print command; source proof unchanged",sf.stages.length===2&&sf.stages[1].before===""&&sf.stages[1].after==="\n#print axioms "+d.name+"\n"&&matches(early,history.early_source)&&matches(source,history.selected_source)&&ed.header===d.header&&ed.proof===d.proof);
 ck("inverse","no inherited source edit or mathematical correction",inv.existing_source_edits===false&&inv.source_corrections.length===0);
 const clean=u0Mask(source);
 ck("source_flags","balanced comments and delimiters",!!u0Pairs(u0Tokens(source))&&!!u0Pairs(u0Tokens(audit)));
 ck("source_flags","same two ordinary options",same([...clean.matchAll(/^set_option\s+([^\n]+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]));
 ck("source_flags","no custom axioms/admission/native proof tactic",!/^\s*axiom\b/m.test(clean)&&!/\b(?:sorry|admit|native_decide|unsafe|by_contra|norm_num)\b/.test(clean));
 ck("source_flags","no proof resource override",!/\b(?:maxHeartbeats|maxRecDepth|compiler\.extract_closed)\b/.test(clean));
 ck("source_flags","complete endpoint print request; no execution claim",(source.match(/#print axioms /g)||[]).length===1&&source.includes("#print axioms "+d.name));
 ck("source_flags","audit full application without fictitious print output",audit.includes(d.name)&&!audit.includes("#print axioms"));
 ck("qualification","current runtime authorities null",[api,closure,contract].every(x=>x.native_run===null&&x.runtime_base===null&&x.provider_carrier===null));
 ck("qualification","full caller and original u0 guard",contract.caller_premises_added===0&&contract.guard==="The existing u17c = 0 implication only."&&Object.values(contract.boundaries).every(x=>x===false));
 ck("qualification","all prohibited work absent",Object.values(A.operations).every(x=>x===false));
 ck("qualification","scope exact18/122/151/27/39",index.scope.old_constructor_terms===122&&index.scope.new_constructor_terms===151&&index.scope.new_physical_facts===29&&index.scope.source_nodes===27&&index.scope.source_edges===39&&index.endpoint.explicit_arguments===18);
 ck("qualification","source authorship and separate conditional follow-on disclosed",I.reviewer_scope.authorship_disclosure.includes("did not author")&&I.reviewer_scope.source_only===true&&I.reviewer_scope.source_edits===0&&I.reviewer_scope.separate_work.length>0);
 if(rows.some(r=>!r.pass))return {status:"FAIL_PRECHECK_SOURCE_REVIEW",checks:rows.length,failed:rows.filter(r=>!r.pass),author_reproduction:"NOT_RUN",rows};
 const author=new Function(I.author_verifier_text+";return verifyOriginal88NextCell;")()(A),expectedAuthor=JSON.parse(I.author_checks_text);
 ck("author_reproduction","author840 reproduced exactly once",same(author,expectedAuthor)&&author.checks===840&&author.failed.length===0&&author.native_executed===false);
 return {schema:"p196-original88-next-cell-independent-checks-v1",status:rows.some(r=>!r.pass)?"FAIL_SOURCE_REVIEW":"PASS_INDEPENDENT_SOURCE_REVIEW_ONLY",checks:rows.length,groups:[...new Set(rows.map(r=>r.group))].length,failed:rows.filter(r=>!r.pass),source:F.source.git_blob,full_audit:F.audit.git_blob,author_reproduction:{checks:840,exact:same(author,expectedAuthor),runs:1},scope:{explicit_arguments:18,retained_witnesses:12,retained_facts:110,appended_physical_facts:29,parent_constructor_terms:122,new_constructor_terms:151,source_nodes:27,source_edges:39},inverse:{pairs:10,stages:12,positions:12,creations:7},native_executed:false,source_corrections:0,scalar_census:false,original_acquisitions:0,provider_calls:0,ref_changes:0,rows};
}
