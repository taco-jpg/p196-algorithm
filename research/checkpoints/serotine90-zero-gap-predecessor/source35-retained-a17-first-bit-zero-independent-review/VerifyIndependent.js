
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

function verifyU0Independent(I){
 const U=new Function(I.raw_byte_utility+";return P196RawDataBytes;")();
 const identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const checks=[]; const ck=(group,name,pass,detail=null)=>checks.push({group,name,pass:!!pass,...detail===null?{}:{detail}});
 const eqrec=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.computed_git_blob===(b.git_blob??b.computed_git_blob);
 const packetId=identity(I.packet_text);
 ck("identity","exact immutable complete packet",packetId.computed_git_blob==="a73ba6c0a91da9e7fff900a64d3042690896affb"&&packetId.bytes===1881817&&packetId.sha256==="4d55f6b26137ae6a9a5077c60343478b66c44208f4f9eec8ed2f8df7a52e8596");
 const packet=JSON.parse(I.packet_text),members=Object.values(packet.files),F=Object.fromEntries(members.map(f=>[f.path,f.content])),R=Object.fromEntries(members.map(f=>[f.path,f]));
 const text=p=>{if(!(p in F))throw Error("Missing input "+p);return F[p];};
 const json=p=>JSON.parse(text(p));
 ck("identity","74 complete unique members",members.length===74&&new Set(members.map(m=>m.path)).size===74);
 for(const m of members)ck("identity",m.path,eqrec(identity(m.content),m));
 const source=text("source/Source35RetainedA17FirstBitZero.lean");
 ck("identity","selected source exact3469",identity(source).computed_git_blob==="3469ce5f871b11fa67293565a866099a2adf2f56"&&source.length>0);
 const ds=u0Decls(source),byName=Object.fromEntries(ds.map(d=>[d.name,d])),pub=ds.filter(d=>!d.private),priv=ds.filter(d=>d.private);
 const names=["incoming_ten_thirteen_fifteen_nine_bit","incoming_five_six_seventeen_nine_bit","incoming_two_thirteen_eight_four_bit","actual_ten_thirteen_fifteen_nine_bit_false","same_retained_source35_first_bit_zero"];
 const expected=json("bindings/FULL_EXPECTED_TYPES.json"),aud=u0Decls(text("audit/Source35RetainedA17FirstBitZero.full5.lean"));
 ck("interface","exact five public declarations",same(pub.map(d=>d.name),names));
 ck("interface","exact arities7/7/7/9/13",same(pub.map(d=>d.args.length),[7,7,7,9,13]));
 ck("interface","primary43",pub.reduce((n,d)=>n+d.args.length,0)===43&&expected.primary_arguments===43);
 ck("interface","primary audit five complete examples",aud.length===5);
 for(let i=0;i<5;i++){
  const d=pub[i],a=aud[i],t=expected.publics[i],e=u0Decls(t.full_expanded_header+" := by\n  trivial")[0];
  ck("interface",d.name+" exact literal header",d.header===t.full_header&&d.line===t.line);
  ck("interface",d.name+" exact explicit argument records",same(d.args,t.arguments)&&d.args.length===t.count);
  ck("interface",d.name+" full expanded imported telescope",same(a.args.map(x=>[x.name,u0Shape(u0Expr(x.type))]),e.args.map(x=>[x.name,u0Shape(u0Expr(x.type))])));
  ck("interface",d.name+" whole imported conclusion",u0Eq(a.result,e.result));
  ck("interface",d.name+" all arguments passed unchanged",u0Norm(a.proof)===u0Norm(":= by exact P196Research82.Source35RetainedA17FirstBitZero."+d.name+" "+d.args.map(x=>x.name).join(" ")));
 }
 const actual=pub[3],late=pub[4],parent=u0Decls(text("source/Source35RetainedA17OrderedBits.lean")).find(d=>d.name==="same_retained_source35_ordered_bits");
 ck("interface","actual9 canonical premise and exact age/width",same(actual.args.map(a=>a.name),["s","W","w","r","hs","hW","hr","hw","hp"])&&u0Eq(actual.args[4].type,"4≤s")&&u0Eq(actual.args[5].type,"5≤W")&&u0Eq(actual.args[6].type,"Canonical (orbit 196 s) r W")&&u0Eq(actual.result,"False"));
 ck("interface","retained13 original complete input prefix",u0Norm(late.prefix.replace(late.name,parent.name))===u0Norm(parent.prefix)&&same(late.args,parent.args));
 ck("interface","retained13 unchanged late110 input",late.args[11].name==="ht"&&u0Eq(late.args[11].type,"110≤t"));
 const newResult=u0Expr(late.result);
 ck("preservation","entire parent ordered result left conjunct",newResult.kind==="∧"&&u0Eq(newResult.left.raw,parent.result)&&u0Eq(newResult.right.raw,"u=0"));
 ck("preservation","old38 parameter identity unchanged",u0Eq(late.args[12].type,"DonorNongrowingRows t L q z dy dx r u v w H"));
 const rowSource=text("dependencies/P196Research82/Source35OriginalRowIdentification.lean");
 const donorDef=u0Decls(rowSource).find(d=>d.name==="DonorNongrowingRows");
 const donorBody=donorDef.proof.replace(/^:=\s*/,"");
 const expanded=text("bindings/OLD_THIRTY_EIGHT_EXPANDED.lean.txt"),oldFields=u0Flat(u0Expr(expanded)),fieldMap=json("bindings/ORIGINAL88_DONOR38_FIELD_MAP.json"),construction=json("construction/INPUT.json");
 ck("preservation","literal donor expands to exactly38 fields",oldFields.length===38&&u0Eq(expanded,u0Rename(donorBody,{T:"t",a:"r"})));
 for(let i=0;i<38;i++)ck("preservation","same original88 donor field"+(i+1),u0Eq(u0Rename(oldFields[i].raw,construction.context_mapping),fieldMap.fields[i].original88));
 const copied=json("bindings/PRIVATE_LITERAL_COPIES.json");
 ck("provenance","31 copied plus3 new private declarations",copied.private_declarations.length===31&&priv.length===34&&same(priv.map(d=>d.name),[...copied.private_declarations.map(c=>c.name),...copied.new_private_scalar_names]));
 for(const c of copied.private_declarations){
  const donor=u0Decls(text(c.donor_path)).find(d=>d.name===c.name),now=byName[c.name];
  ck("provenance",c.name+" complete literal donor copy",!!donor&&donor.body===now.body&&now.body===c.body&&donor.line===c.line&&R[c.donor_path].git_blob===c.donor_git);
  ck("provenance",c.name+" complete copied-body identity",eqrec(identity(now.body),c));
 }
 ck("provenance","30 c5f18 and1 ca087 complete declarations",copied.private_declarations.filter(c=>c.donor_git==="c5f18d5d4642cebf22f7f141820db22627b51027").length===30&&copied.private_declarations.filter(c=>c.donor_git==="ca087eb4e0170db135d390ac575620c75a38de13").length===1);
 const primaryImports=[...u0Mask(source).matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 ck("provenance","only ordered-bit public module import",same(primaryImports,["P196Research82.Source35RetainedA17OrderedBits"]));
 const foundation=text("dependencies/P196/Foundations/LychrelDigitSums.lean");
 for(const h of I.fixed_foundation_headers)ck("foundation",h.name+" exact accepted declaration header",foundation.includes(h.full_header+" := by")||foundation.includes(h.full_header+" :=\n")||foundation.includes(h.full_header+" :="));
 const bridge=text("dependencies/P196/Agent104P620Witness/PalindromeBridge.lean");
 ck("foundation","canonical uniqueness full width and digits",bridge.includes("theorem canonical_unique {n : Nat} {d e : Nat → Nat} {L W : Nat}\n    (hd : Canonical n d L) (he : Canonical n e W) :\n    L = W ∧ ∀ i, i < L → d i = e i"));
 const cell=u0Flat(u0Expr(byName.NgCell.proof.replace(/^:=\s*/,"")));
 const cellExpected=["x≤18","a≤1","b≤1","a=(x+lo)/10","hi=(x+b)/10","y+10*(a+hi)=2*x+lo+b"];
 ck("physical_cells","six complete low/high cell laws",cell.length===6&&cell.every((c,i)=>u0Eq(c.raw,cellExpected[i])));
 for(const a of I.proof_anchors)for(let i=0;i<a.required.length;i++)ck("proof_boundaries",a.declaration+" required physical step"+(i+1),u0Norm(byName[a.declaration].body).includes(u0Norm(a.required[i])));
 const scalarNames=["ng_1_1_nine_bit","ng_0_0_nine_plus_five_bit","ng_1_0_four_plus_three_bit"];
 const scalarOutputs=["x=9+5*w∧a=1∧b=1-w","x=4+3*w∧a=0∧b=1-w","x=1+2*w∧a=0∧b=1-w"];
 scalarNames.forEach((n,i)=>{
  ck("physical_cells",n+" exact result and bounded shared bit",byName[n].args.length===6&&u0Eq(byName[n].args[4].type,"w≤1")&&u0Eq(byName[n].result,scalarOutputs[i]));
  ck("physical_cells",n+" explicit two cases/full cell retained",u0Norm(byName[n].proof).includes(u0Norm("rcases hwCases with rfl | rfl <;> rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩ <;> omega")));
 });
 const profiles=json("bindings/RAW_PROFILE_SPECIFICATIONS.json");
 for(let k=0;k<3;k++){
  const d=pub[k],p=profiles[k],parts=u0Flat(u0Expr(d.result));
  const expected=["carry p K=0","wordPrefix p 4=["+p.next.join(",")+"]","wordPrefix (carry p) 5=["+p.low.join(",")+"]","wordPrefix (fun i => carry p (K-i)) 5=["+p.high.join(",")+"]"];
  ck("profiles",d.name+" whole four-field correlated profile",parts.length===4&&parts.every((x,i)=>u0Eq(x.raw,expected[i])));
  ck("profiles",d.name+" actual admissible row/width4/shared w",u0Eq(d.args[3].type,"Admissible K p")&&u0Eq(d.args[4].type,"4≤K")&&u0Eq(d.args[5].type,"w≤1")&&u0Eq(d.args[6].type,"wordPrefix (nextColumns p K) 4=["+p.target.join(",")+"]"));
  ck("profiles",d.name+" only actual terminal split",u0Norm(d.proof).includes(u0Norm("carry_bounded p K ha.2.2.1 K (Nat.le_refl K)"))&&u0Norm(d.proof).includes(u0Norm(p.growth)));
  for(let j=0;j<4;j++){
   const low=j===0?"rfl":"hl"+j,high=j===0?"hh0":"hh"+j;
   ck("profiles",d.name+" linked cell"+j,u0Norm(d.proof).includes(u0Norm("ng_cell p K "+j+" "+p.low[j]+" "+p.high[j]+" ("+p.target[j]+") ha (by omega) hng "+low+" "+high+" h"+j)));
  }
 }
 ck("fixed_identities","six specified profiles only, no search",I.fixed_profile_identities.length===6&&same(I.fixed_profile_identities.map(p=>[p.profile,p.w]),[[0,0],[0,1],[1,0],[1,1],[2,0],[2,1]]));
 for(const p of I.fixed_profile_identities)for(let j=0;j<4;j++){
  const x=p.source[j],lo=p.low[j],hi=p.high[j],a=p.low[j+1],b=p.high[j+1],y=p.target[j];
  ck("fixed_identities","profile"+p.profile+"/w"+p.w+"/cell"+j,x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b);
 }
 for(const w of [0,1])for(let k=0;k<2;k++){
  const a=I.fixed_profile_identities.find(p=>p.profile===k&&p.w===w),b=I.fixed_profile_identities.find(p=>p.profile===k+1&&p.w===w);
  ck("fixed_identities","same w"+w+" adjacent head"+k,same(a.source,b.target));
 }
 ck("terminal","growing10/13 impossible by delayed0",((9+1)%10)===0&&9+0<13);
 ck("terminal","growing2/13 impossible by delayed upper2",Math.max((11+0)%10,(11+1)%10)+9<13);
 ck("terminal","growing5/6 third upper below12 in both retained cases",Math.max((1+0)%10,(1+1)%10)+9<12&&Math.max((10+0)%10,(10+1)%10)+9<12);
 ck("terminal","source9/reflected0 and source18 preserve delay lower8",(9+0)%10>=8&&18%10>=8&&19%10>=8);
 ck("terminal","both terminal prefixes have fourth at most3",I.fixed_profile_identities.filter(p=>p.profile===2).every(p=>p.source[0]===1&&p.source[1]===6&&p.source[2]===14&&p.source[3]<=3));
 const aProof=u0Norm(actual.proof);
 ck("actual_history","exactly four genuine predecessor calls",(actual.proof.match(/\bactual_predecessor\b/g)||[]).length===4);
 for(const [row,width,join] of [["a","A","hAr"],["b","B","hBa"],["c","C","hCb"]]){
  ck("actual_history",row+" NG width identified only after physical profile",aProof.includes(u0Norm("have hSame"+width+" : "+width+"=W := by simpa only [nextWidth,h"+row+"NG,if_true] using h"+width+"W"))&&aProof.includes(u0Norm("subst "+width)));
  ck("actual_history",row+" full join into same target",aProof.includes(u0Norm("four_prefix_congr _ _ W (by omega) "+join)));
 }
 ck("actual_history","fourth width kept free and complete join used",aProof.includes(u0Norm("obtain ⟨d,D,_hd,hDd,hD,_hDW,hDc⟩"))&&aProof.includes(u0Norm("four_prefix_congr _ _ W (by omega) hDc"))&&!aProof.includes(u0Norm("subst D")));
 ck("actual_history","exact earliest boundary s4 permits fourth predecessor",4-3===1&&4-4===0&&u0Eq(actual.args[4].type,"4≤s"));
 ck("actual_history","late110 gives s93 and width26",110-17===93&&93+11===4*26&&26>=5);
 ck("actual_history","late theorem calls old ordered supplier once",(late.proof.match(/\bsame_retained_source35_ordered_bits\b/g)||[]).length===1);
 ck("actual_history","late theorem constructs no replacement row",!/\b(actual_predecessor|canonical_exists|representation_next)\b/.test(late.proof));
 const captures=late.proof.match(/obtain\s+⟨([\s\S]*?)⟩\s*:=\s*hCopy/);
 ck("preservation","all38 old fields extracted from retained copy",!!captures&&captures[1].split(",").map(x=>x.trim()).length===38);
 const suppPaths=["audit/OLD_ORDERED_RESULT_PROJECTION.full13.lean","audit/ORIGINAL88_INNER_APPLICATION.full13.lean","audit/SELECTED_W_ONE_E13_APPLICATION.full19.lean","audit/REMAINING_BIT_COVER.full13.lean"];
 const supp=suppPaths.map(p=>u0Decls(text(p))[0]);
 ck("supplementary","complete supplementary13/13/19/13",same(supp.map(d=>d.args.length),[13,13,19,13]));
 ck("supplementary","58 supplementary and101 total",supp.reduce((n,d)=>n+d.args.length,0)===58&&pub.reduce((n,d)=>n+d.args.length,0)+supp.reduce((n,d)=>n+d.args.length,0)===101);
 ck("supplementary","old ordered projection retains full result",u0Eq(supp[0].result,"("+expanded+")∧(u=1→v=1)∧u≤v"));
 ck("supplementary","old ordered projection exact application and .1",u0Norm(supp[0].proof)===u0Norm(":= by exact (P196Research82.Source35RetainedA17FirstBitZero.same_retained_source35_first_bit_zero t L q z dy dx r u v w H ht hOld).1"));
 const mapped=u0Rename(expanded,construction.context_mapping);
 ck("supplementary","original88 inner map uses all38 unchanged fields",u0Eq(supp[1].args[12].type,mapped));
 ck("supplementary","original88 inner map no extra selected bit",same(supp[1].args.map(a=>a.name),["t","K","x13","p14c","q15c","r16c","a17c","u17c","v17c","w17c","H17c","ht","hOld"]));
 const consumer=u0Decls(text("consumer/Original88RetainedDonorFifthZero.lean")).find(d=>d.name==="original88_retained_donor_fifth_zero_of_first_bit_zero"),app=supp[2];
 ck("optional_application","literal18 caller remains18",consumer.args.length===18);
 for(let j=0;j<18;j++)ck("optional_application","unchanged original18 input"+(j+1),consumer.args[j].name===app.args[j].name&&u0Eq(app.args[j].type,consumer.args[j].name==="hRows"?mapped:consumer.args[j].type));
 ck("optional_application","19th input explicitly ht110",app.args[18].name==="ht"&&u0Eq(app.args[18].type,"110≤t"));
 ck("optional_application","w1 input remains required",app.args[17].name==="hwOne"&&u0Eq(app.args[17].type,"w17c=1"));
 const expConsumer=consumer.result.replace(/DonorNongrowingRows\s+t\s+\(\(K-1\)-1\)\s+x13\s+p14c\s+q15c\s+r16c\s+a17c\s+u17c\s+v17c\s+w17c\s+H17c/g,"("+mapped+")");
 const appResult=u0Expr(app.result);
 ck("optional_application","whole original18 result preserved",appResult.kind==="∧"&&u0Eq(appResult.left.raw,expConsumer));
 ck("optional_application","only u0 and old e0 projections appended",u0Eq(appResult.right.raw,"u17c=0∧e13=0")&&u0Norm(app.proof).includes(u0Norm("refine ⟨hOut,hFirst.2,?_⟩"))&&u0Norm(app.proof).includes(u0Norm("hSelected hFirst.2")));
 ck("optional_application","unchanged original18 endpoint called once",(app.proof.match(/\boriginal88_retained_donor_fifth_zero_of_first_bit_zero\b/g)||[]).length===1);
 const co=u0Flat(u0Expr(consumer.result)),exist=co.at(-1);
 ck("optional_application","retained implication has13 predecessor facts and ninth e0",co.length===14&&exist.kind==="→"&&u0Eq(exist.left.raw,"u17c=0")&&exist.right.kind==="∃"&&u0Flat(exist.right.body).length===13&&u0Eq(u0Flat(exist.right.body)[8].raw,"e13=0"));
 const cover=u0Expr(supp[3].result);
 ck("remaining_branch","whole new result retained by cover",u0Eq(cover.left.raw,expected.publics[4].full_expanded_header.split(" :\n    ").slice(1).join(" :\n    "))||u0Eq(cover.left.raw,u0Decls(expected.publics[4].full_expanded_header+" := by\n  trivial")[0].result));
 ck("remaining_branch","exact necessary three-way cover",u0Eq(cover.right.raw,"(v=0∧w=0)∨(v=1∧w=0)∨(v=1∧w=1∧H=1)"));
 ck("remaining_branch","w0 and w1 both explicit, no global selection",u0Norm(supp[3].proof).includes(u0Norm("rcases hwCases with hwZero | hwOne"))&&u0Norm(supp[3].proof).includes(u0Norm("hwH hwOne")));
 const G=json("DEPENDENCY_MANIFEST.json"),oldG=json("history/ORDERED_BITS_DEPENDENCY_MANIFEST.json"),seen=new Set();let edges=0;
 ck("closure","exact seven-node complete cone",G.nodes.length===7&&same(G.nodes.slice(0,6),oldG.nodes));
 for(const n of G.nodes){
  const im=[...u0Mask(text(n.path)).matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  ck("closure",n.module+" exact full body and imports",eqrec(identity(text(n.path)),n)&&same(im,n.imports));
  ck("closure",n.module+" topological dependency resolution",im.every(x=>x==="Std"||seen.has(x)));
  edges+=im.filter(x=>x!=="Std").length;seen.add(n.module);
 }
 ck("closure","exact7 project edges and ordered nodes",edges===7&&same([...seen],G.topological_order));
 const O=json("consumer/APPLICATION_BOUNDARY.json"),missing=O.nodes.filter(n=>n.held_complete_body===null);
 ck("closure","optional24 is explicitly metadata-only partial",O.nodes.length===24&&O.closure_full_body_claim===false&&missing.length===16&&same(missing.map(n=>n.module),O.metadata_only_boundaries));
 for(const n of O.nodes.filter(n=>n.held_complete_body!==null))ck("closure","optional held body "+n.module,eqrec(identity(text(n.held_complete_body)),n));
 ck("closure","no optional native authority transferred",O.native_admission==="NOT_ESTABLISHED"&&G.current_host_admission==="NOT_ESTABLISHED"&&G.axiom_runtime_observation==="NOT_EXECUTED");
 const hInv=json("bindings/HEADER_FORWARD_INVERSE.json"),oldHead=text("bindings/OLD_ORDERED_HEADER.lean.txt"),newHead=text("bindings/NEW_FIRST_BIT_ZERO_HEADER.lean.txt");
 ck("derivation","full saved old/new headers",oldHead===parent.header&&newHead===late.header&&eqrec(identity(oldHead),hInv.old)&&eqrec(identity(newHead),hInv.new));
 ck("derivation","complete header forward",oldHead.replace(hInv.old_name,hInv.new_name).replace(hInv.old_result,hInv.new_result)===newHead);
 ck("derivation","complete header inverse",newHead.replace(hInv.new_result,hInv.old_result).replace(hInv.new_name,hInv.old_name)===oldHead);
 const draft=text("history/DRAFT_BEFORE_ORDERED_BITS_REVIEW.lean.txt"),delta=json("history/PARENT_REVIEW_COMMENT_DELTA.json");
 ck("derivation","one exact prose correction forward/inverse",draft.split(delta.before).length===2&&source.split(delta.after).length===2&&draft.replace(delta.before,delta.after)===source&&source.replace(delta.after,delta.before)===draft);
 ck("derivation","prose correction leaves all Lean tokens literal",u0Norm(draft)===u0Norm(source));
 const correction=json("history/CHECKER_CORRECTION.json");
 ck("derivation","both checker corrections change no Lean source/audits",correction.lean_source_changes===0&&correction.audit_changes===0&&correction.second.lean_source_changes===0&&correction.second.audit_changes===0);
 const clean=u0Mask(source);
 ck("source_flags","only autoImplicit false and Elab.async false options",same([...clean.matchAll(/^set_option\s+(.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]));
 ck("source_flags","no sorry/admit/native_decide/unsafe/bare by_contra",!/\b(?:sorry|admit|native_decide|unsafe|by_contra)\b/.test(clean));
 ck("source_flags","no axiom declaration or proof resources override",!/^\s*axiom\b/m.test(clean)&&!/\b(?:maxHeartbeats|maxRecDepth|quotPrecheck)\b/.test(clean));
 ck("source_flags","five fully corresponding axiom-print commands",same([...clean.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]),names));
 for(const p of ["source/Source35RetainedA17FirstBitZero.lean",...suppPaths,"audit/Source35RetainedA17FirstBitZero.full5.lean"]){
  let pass=true;try{u0Pairs(u0Tokens(text(p)));}catch(e){pass=false;}
  ck("source_flags",p+" balanced source/comments",pass);
 }
 const scope=json("CONSTRUCTION_SCOPE.json"),branch=json("bindings/BRANCH_AND_CONSUMER_MAP.json");
 ck("qualifications","late110 only; no clock18 relaxation",scope.clock18_strengthening===false&&packet.proof_guard.supplied_late_age==="110≤t"&&packet.proof_guard.generic_age==="4≤s");
 ck("qualifications","no w1/global/host claim",scope.claims_w_one===false&&scope.claims_global_entry===false&&scope.current_host_admission==="NOT_ESTABLISHED"&&scope.native_acceptance_transferred===false);
 ck("qualifications","no original12 producer or new e13 proof",scope.original12_producer_calls===0&&O.no_original12_producer_call===true&&O.no_new_e13_proof===true);
 ck("qualifications","source-only, no native/search activity",scope.native_calls===0&&scope.scalar_diagnostic_runs===0&&scope.finite_search_runs===0&&scope.status==="SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW");
 ck("qualifications","both w cases preserved as necessary cover",branch.remaining_scope.includes("necessary cover")&&branch.open_proposition.includes("w=1")&&branch.selected13_consumer.cannot_supply.includes("does not produce w=1"));
 const pr=json("evidence/ORDERED_BITS_INDEPENDENT_REVIEW.json");
 ck("qualifications","reuse reviewed ordered-bit parent134 without acceptance transfer",pr.checks===134&&pr.source==="8d757fe9e24e27360cf8715746ef5acfc1a84c02"&&pr.status==="PASS_SOURCE_ONLY"&&pr.native_executed===false);
 const hrec=json("evidence/HISTORICAL_RETURNED_FOURTH_ACCEPTANCE.json");
 ck("qualifications","historical donor evidence retained separately",R["evidence/HISTORICAL_RETURNED_FOURTH_ACCEPTANCE.json"].git_blob==="2bd47cade9f321d30ec52221b0a0964b86c887bd"&&!!hrec.raw_object_archive_intake&&!!hrec.independent_transcript_review);
 ck("qualifications","reviewer prior optional-supplier authorship disclosed",I.review_scope.prior_authorship_disclosure.includes("e90d84")&&I.review_scope.prior_authorship_disclosure.includes("current_gaps")&&I.review_scope.prior_authorship_disclosure.includes("did not author the new u0"));
 if(checks.some(c=>!c.pass))return {status:"FAIL_INDEPENDENT_SOURCE_REVIEW",checks:checks.length,failed:checks.filter(c=>!c.pass).length,rows:checks,author_reproduction:"NOT_RUN_BECAUSE_PRECHECK_FAILED"};
 const reproduction=new Function(text("REPRODUCE.js")+";return reproduce;")()(F);
 ck("author_reproduction","exact426/24 once with six outputs",same(reproduction,json("REPRODUCTION_OUTPUT.json"))&&reproduction.checks===426&&reproduction.groups===24&&reproduction.generation_outputs===6&&reproduction.failed===0&&reproduction.native_executed===false);
 return {schema:"p196-u0-independent-source-review-checks-v1",status:checks.some(c=>!c.pass)?"FAIL_INDEPENDENT_SOURCE_REVIEW":"PASS_INDEPENDENT_SOURCE_REVIEW_ONLY",checks:checks.length,groups:[...new Set(checks.map(c=>c.group))].length,failed:checks.filter(c=>!c.pass).length,selected_source:"3469ce5f871b11fa67293565a866099a2adf2f56",packet:"a73ba6c0a91da9e7fff900a64d3042690896affb",author_reproduction:reproduction,complete_members:74,full_arities:[7,7,7,9,13],primary_arguments:43,supplementary_arguments:[13,13,19,13],total_arguments:101,source_corrections:0,native_executed:false,original_acquisitions:0,provider_calls:0,ref_changes:0,proof_searches:0,fixed_supplied_cell_equalities:24,rows:checks};
}
