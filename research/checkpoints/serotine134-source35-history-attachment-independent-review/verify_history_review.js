"use strict";
function makeStreamingDigests(){
 const K=[1116352408,1899447441,3049323471,3921009573,961987163,1508970993,2453635748,2870763221,3624381080,310598401,607225278,1426881987,1925078388,2162078206,2614888103,3248222580,3835390401,4022224774,264347078,604807628,770255983,1249150122,1555081692,1996064986,2554220882,2821834349,2952996808,3210313671,3336571891,3584528711,113926993,338241895,666307205,773529912,1294757372,1396182291,1695183700,1986661051,2177026350,2456956037,2730485921,2820302411,3259730800,3345764771,3516065817,3600352804,4094571909,275423344,430227734,506948616,659060556,883997877,958139571,1322822218,1537002063,1747873779,1955562222,2024104815,2227730452,2361852424,2428436474,2756734187,3204031479,3329325298];
 const MAX_INPUT=64*1024*1024+64;
 const rotr=(x,n)=>(x>>>n)|(x<<(32-n)),rol=(x,n)=>(x<<n)|(x>>>(32-n));
 const need=(b,c)=>{if(!b)throw Error(c);};
 function create(kind){
  need(kind==="sha256"||kind==="sha1","DIGEST_KIND");
  return {kind,h:kind==="sha256"?[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]:[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],tail:[],total:0,finished:false};
 }
 function block(s,v,off,w){
  for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4,false);
  if(s.kind==="sha256"){
   for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))>>>0;}
   let[a,b,c,d,e,f,g,h]=s.h;
   for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}
   const x=[a,b,c,d,e,f,g,h];for(let i=0;i<8;i++)s.h[i]=(s.h[i]+x[i])>>>0;
  }else{
   for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
   let[a,b,c,d,e]=s.h;
   for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30);b=a;a=t;}
   const x=[a,b,c,d,e];for(let i=0;i<5;i++)s.h[i]=(s.h[i]+x[i])>>>0;
  }
 }
 function update(s,data){
  need(data instanceof Uint8Array,"DIGEST_BYTES");need(!s.finished,"DIGEST_ALREADY_FINISHED");
  need(Number.isSafeInteger(s.total)&&s.total>=0&&s.total+data.length<=MAX_INPUT,"DIGEST_SIZE");
  need(Array.isArray(s.tail)&&s.tail.length<64,"DIGEST_TAIL");const w=new Uint32Array(80);let p=0;
  if(s.tail.length){const take=Math.min(64-s.tail.length,data.length);for(let i=0;i<take;i++)s.tail.push(data[i]);p=take;if(s.tail.length===64){const b=Uint8Array.from(s.tail);block(s,new DataView(b.buffer),0,w);s.tail=[];}}
  const v=new DataView(data.buffer,data.byteOffset,data.byteLength);
  while(p+64<=data.length){block(s,v,p,w);p+=64;}
  for(;p<data.length;p++)s.tail.push(data[p]);
  s.total+=data.length;return s;
 }
 function finish(s){
  need(!s.finished,"DIGEST_ALREADY_FINISHED");need(s.tail.length<64,"DIGEST_TAIL");
  const b=new Uint8Array(s.tail.length<56?64:128);b.set(s.tail);b[s.tail.length]=128;
  const v=new DataView(b.buffer);v.setUint32(b.length-8,Math.floor(s.total/0x20000000),false);v.setUint32(b.length-4,(s.total*8)>>>0,false);
  const w=new Uint32Array(80);for(let i=0;i<b.length;i+=64)block(s,v,i,w);
  s.finished=true;s.tail=[];return s.h.map(x=>x.toString(16).padStart(8,"0")).join("");
 }
 const table=new Uint32Array(256);for(let i=0;i<256;i++){let x=i;for(let k=0;k<8;k++)x=x&1?0xedb88320^(x>>>1):x>>>1;table[i]=x>>>0;}
 function crcUpdate(state,data){let c=state>>>0;for(let i=0;i<data.length;i++)c=table[(c^data[i])&255]^(c>>>8);return c>>>0;}
 function crcFinish(state){return (state^0xffffffff)>>>0;}
 function ascii(text){need([...text].every(c=>c.charCodeAt(0)<128),"NON_ASCII_PREFIX");return Uint8Array.from(text,c=>c.charCodeAt(0));}
 function gitCreate(size){need(Number.isSafeInteger(size)&&size>=0&&size<=64*1024*1024,"GIT_BLOB_SIZE");const s=create("sha1");update(s,ascii("blob "+size+"\0"));return s;}
 return {create,update,finish,crcUpdate,crcFinish,gitCreate};
}

const D=makeStreamingDigests();
function hashText(s){const bytes=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)bytes.push(n);else if(n<2048)bytes.push(192|(n>>6),128|(n&63));else if(n<65536)bytes.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else bytes.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}const b=Uint8Array.from(bytes),a=D.create("sha256"),g=D.gitCreate(b.length);D.update(a,b);D.update(g,b);return{bytes:b.length,sha256:D.finish(a),git_blob:D.finish(g)};}

function sourceDeclarations(s){
 const ms=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)\b/gm)];
 return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.search(/^#print axioms /m);return{name:m[3],kind:m[2],private:!!m[1],start:m.index,end:end<0?s.length:end,text:s.slice(m.index,end<0?s.length:end)};});
}
function binders(type){
 let p=0,ans=[];while(p<type.length){while(p<type.length&&/\s/.test(type[p]))p++;if(type[p]!=="(")break;const start=++p;let depth=1;while(p<type.length&&depth){if(type[p]==="(")depth++;else if(type[p]===")")depth--;p++;}const g=type.slice(start,p-1);ans.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));}return ans;
}


function verifyHistoryAttachment(R){
 const checks=[];const C=(id,condition,evidence={})=>checks.push({id,status:condition?"PASS":"FAIL",evidence});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>s.replace(/\s+/g," ").trim();
 const sig=d=>d.text.slice(d.text.indexOf(d.name)+d.name.length,d.text.indexOf(":="));
 const body=d=>d.text.slice(d.text.indexOf(":=")+2).trim();
 const src=R.inputs.source.content,audit=R.inputs.audit.content;
 const A=JSON.parse(R.docs["API_BINDINGS.json"].content),deps=JSON.parse(R.docs["DEPENDENCY_AND_REUSE_BINDINGS.json"].content);
 const module="P196.Actual196NongrowthAdjacency.Source35FiveTwoThreeZeroHistoryAttachment";
 const expectedNames=["selected_source35_history_fifth_columns","actual196_selected_source35_five_two_three_zero_fifth_profile"];
 const names=expectedNames.map(n=>module+"."+n),decls=sourceDeclarations(src),pub=decls.filter(d=>!d.private&&d.kind==="theorem");
 C("actual_pair",R.identity.pair==="7aaa1810a6a674ff5fa2795b95bc390ab2eb7426");
 C("actual_final",R.identity.final==="8ec2148ea63ba9d89f2f80d5accc33fd4f413205");
 const expectedPins={
 source:{bytes:15174,git_blob:"a5106109d00ae6f739081697ce8603de672e1555",sha256:"59f4dfbcb857b989070cf23392a6302bef608b81b5e993324db1a1f6f4b93ff9"},
 audit:{bytes:6507,git_blob:"fe833e9fa455a99ed3955d5891c70454c2a24a3d",sha256:"509504043c751740590b1252c639e863441b874ddbfe6171f786d480a85bd7bc"},
 first_edge_source:{bytes:18169,git_blob:"5a1a6c085e30c0696057cfddf27d599ae3760c67",sha256:"a8435b4d856bd2f052be7ac3d0f2ceda15bb1368c20e9fa510f121e359f9c256"},
 first_edge_review:{bytes:19843,git_blob:"c34679491cdf8ed821dffcfe5678719e5c6870ac",sha256:"e27654d5d0a5a47381471d9bcbb8dbe536502f48fe0d54323a057f64b0df5eb9"},
 source35_saved_acceptance:{bytes:38306,git_blob:"a7d5b36358ac84271b6e559b5cf18b95b8691da0",sha256:"cd29eca6ee7a886fa4b3ce0f5ab42207c456c33d8d0846f2ba6e656e41868fa8"}
 };
 for(const [role,item] of Object.entries(R.inputs)){
  const pin=hashText(item.content);C("read_hash_"+role,pin.bytes===item.pin.bytes&&pin.git_blob===item.pin.git_blob&&pin.sha256===item.pin.sha256,{path:item.path,pin});
  if(item.reported_git)C("github_blob_"+role,pin.git_blob===item.reported_git);
  if(expectedPins[role])C("independent_pin_"+role,eq(pin,{bytes:expectedPins[role].bytes,sha256:expectedPins[role].sha256,git_blob:expectedPins[role].git_blob}));
 }
 for(const [name,item] of Object.entries(R.docs)){const pin=hashText(item.content);C("author_document_hash_"+name,pin.bytes===item.pin.bytes&&pin.git_blob===item.pin.git_blob&&pin.sha256===item.pin.sha256&&(!item.reported_git||pin.git_blob===item.reported_git)&&(!item.directory_git||pin.git_blob===item.directory_git),{path:item.path,pin});}
 for(const role of ["source","audit"])C("paired_origin_"+role,R.inputs[role].commit===R.identity.pair&&A[role].commit===R.identity.pair&&A[role].path===R.inputs[role].path&&A[role].git_blob===R.inputs[role].pin.git_blob&&A[role].sha256===R.inputs[role].pin.sha256);
 const imports=[...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 const expectedImports=["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Source35FifthColumnConstraint","P196.Actual196NongrowthAdjacency.TenFourSurvivingParentIncomingProfile","P196.Actual196NongrowthAdjacency.FiveTwoThreeZeroGuardedCanonicalFifth"];
 C("exact_direct_imports",eq(imports,expectedImports)&&eq(A.imports,expectedImports));
 C("full_audit_single_import",eq([...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[module]));
 C("two_public_theorems_only",decls.length===2&&eq(pub.map(d=>d.name),expectedNames));
 C("one_named_history_structure",eq([...src.matchAll(/^structure (\w+)/gm)].map(m=>m[1]),["SelectedHistory"]));
 C("source_namespace",src.includes("namespace "+module+"\n")&&src.trim().endsWith("end "+module));
 const options=[...src.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]);
 C("fixed_resource_options",eq(options,["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));
 C("audit_same_options",eq([...audit.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),options));
 const code=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 C("no_holes_or_axiom_injection",!(/\b(sorry|admit|sorryAx|native_decide|unsafe)\b/.test(code))&&!/^(axiom|constant|opaque)\s/m.test(code));
 const prints=[...src.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),auditPrints=[...audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 C("source_full2_axiom_commands",eq(prints,names));C("audit_full2_axiom_commands",eq(auditPrints,names));
 C("source_prints_inside_namespace",src.lastIndexOf("#print axioms ")<src.lastIndexOf("end "+module));
 const em=[...audit.matchAll(/^example\b/gm)],examples=em.map((m,i)=>{const end=i+1<em.length?em[i+1].index:audit.indexOf("#print axioms",m.index);const txt=audit.slice(m.index,end);return{type:txt.slice("example".length,txt.indexOf(":=")),body:txt.slice(txt.indexOf(":=")+2).trim()};});
 C("full_two_imported_examples",examples.length===2);
 const fullTypes={},rawTypes={},auditTypes={},rawAuditTypes={},orders={},applications={},typePins={};
 for(let i=0;i<pub.length;i++){
  const n=names[i],raw=sig(pub[i]),a=examples[i],entry=A.endpoints[i],args=binders(raw);
  rawTypes[n]=raw;fullTypes[n]=raw.trim();rawAuditTypes[n]=a.type;auditTypes[n]=a.type.trim();orders[n]=args;applications[n]=args.join(" ");
  typePins[n]={raw:hashText(raw),trimmed:hashText(raw.trim()),audit_raw:hashText(a.type)};
  C("literal_raw_type_"+i,raw===a.type,{bytes:hashText(raw).bytes});
  C("documented_type_"+i,entry.endpoint===n&&entry.type_raw===raw&&entry.type_trimmed===raw.trim()&&entry.audit_type_raw===a.type);
  C("all_callers_"+i,args.length===[13,14][i]&&eq(args,entry.arguments)&&args.join(" ")===entry.application,{arguments:args});
  C("documented_type_pins_"+i,eq(hashText(raw),{bytes:entry.raw_pin.bytes,sha256:entry.raw_pin.sha256,git_blob:entry.raw_pin.git_blob})&&eq(hashText(raw.trim()),{bytes:entry.trimmed_pin.bytes,sha256:entry.trimmed_pin.sha256,git_blob:entry.trimmed_pin.git_blob}));
  C("direct_audit_application_"+i,norm(a.body)==="by exact "+n+" "+args.join(" "));
  C("terminal_fifth_premise_"+i,raw.includes("(he : e ≤ 1) (hq4 : columnSum q W 4 = 2+9*e)"));
  C("same_history_explicit_"+i,raw.includes("(history : SelectedHistory k W q z y x a H)")&&raw.includes("(hW : 6 ≤ W)"));
 }


 const structureStart=src.indexOf("structure SelectedHistory "),structureEnd=src.indexOf("\ntheorem ",structureStart),structure=src.slice(structureStart,structureEnd).trim();
 const fields={};for(const m of structure.matchAll(/^  (\w+) : (.+)$/gm))fields[m[1]]=m[2];
 const expectedFields={
 q_canonical:"Canonical (orbit 196 (k+4)) q W",
 q_columns:"[columnSum q W 0,columnSum q W 1,columnSum q W 2,columnSum q W 3] = [10,4,4,12]",
 z_canonical:"Canonical (orbit 196 (k+3)) z W",z_nongrowing:"carry (columnSum z W) W = 0",z_width:"nextWidth (columnSum z W) W = W",
 z_columns:"[columnSum z W 0,columnSum z W 1,columnSum z W 2,columnSum z W 3] = [5,2,2,6]",
 z_low:"[carry (columnSum z W) 0,carry (columnSum z W) 1,carry (columnSum z W) 2,carry (columnSum z W) 3,carry (columnSum z W) 4] = [0,0,0,0,0]",
 z_high:"[carry (columnSum z W) W,carry (columnSum z W) (W-1),carry (columnSum z W) (W-2),carry (columnSum z W) (W-3),carry (columnSum z W) (W-4)] = [0,0,0,0,0]",
 z_digits:"∀ i : Nat, i < W → output (columnSum z W) i = q i",
 z_join:"∀ i : Nat, i < W → nextColumns (columnSum z W) W i = columnSum q W i",
 y_canonical:"Canonical (orbit 196 (k+2)) y W",y_nongrowing:"carry (columnSum y W) W = 0",y_width:"nextWidth (columnSum y W) W = W",
 y_columns:"[columnSum y W 0,columnSum y W 1,columnSum y W 2,columnSum y W 3] = [2,11,0,13]",
 y_low:"[carry (columnSum y W) 0,carry (columnSum y W) 1,carry (columnSum y W) 2,carry (columnSum y W) 3,carry (columnSum y W) 4] = [0,0,1,0,1]",
 y_high:"[carry (columnSum y W) W,carry (columnSum y W) (W-1),carry (columnSum y W) (W-2),carry (columnSum y W) (W-3),carry (columnSum y W) (W-4)] = [0,1,0,1,0]",
 y_digits:"∀ i : Nat, i < W → output (columnSum y W) i = z i",
 y_join:"∀ i : Nat, i < W → nextColumns (columnSum y W) W i = columnSum z W i",
 x_canonical:"Canonical (orbit 196 (k+1)) x W",x_nongrowing:"carry (columnSum x W) W = 0",x_width:"nextWidth (columnSum x W) W = W",
 x_columns:"[columnSum x W 0,columnSum x W 1,columnSum x W 2,columnSum x W 3] = [1,5,10,6]",
 x_low:"[carry (columnSum x W) 0,carry (columnSum x W) 1,carry (columnSum x W) 2,carry (columnSum x W) 3,carry (columnSum x W) 4] = [0,0,0,1,0]",
 x_high:"[carry (columnSum x W) W,carry (columnSum x W) (W-1),carry (columnSum x W) (W-2),carry (columnSum x W) (W-3),carry (columnSum x W) (W-4)] = [0,0,1,0,0]",
 x_digits:"∀ i : Nat, i < W → output (columnSum x W) i = y i",
 x_join:"∀ i : Nat, i < W → nextColumns (columnSum x W) W i = columnSum y W i",
 a_canonical:"Canonical (orbit 196 k) a (W-1)",a_growing:"carry (columnSum a (W-1)) (W-1) = 1",a_width:"nextWidth (columnSum a (W-1)) (W-1) = W",
 a_columns:"[columnSum a (W-1) 0,columnSum a (W-1) 1,columnSum a (W-1) 2,columnSum a (W-1) 3] = [10,4,6,0]",
 a_low:"[carry (columnSum a (W-1)) 0,carry (columnSum a (W-1)) 1,carry (columnSum a (W-1)) 2,carry (columnSum a (W-1)) 3,carry (columnSum a (W-1)) 4] = [0,1,0,0,0]",
 a_high:"[carry (columnSum a (W-1)) (W-1),carry (columnSum a (W-1)) ((W-1)-1),carry (columnSum a (W-1)) ((W-1)-2),carry (columnSum a (W-1)) ((W-1)-3),carry (columnSum a (W-1)) ((W-1)-4)] = [1,0,0,0,H]",
 a_digits:"∀ i : Nat, i < W → extended (columnSum a (W-1)) (W-1) i = x i",
 a_join:"∀ i : Nat, i < W → nextColumns (columnSum a (W-1)) (W-1) i = columnSum x W i",
 H_bit:"H ≤ 1"
 };
 C("all35_history_fields_ordered",eq(Object.keys(fields),Object.keys(expectedFields))&&Object.keys(fields).length===35);
 for(const [n,type] of Object.entries(expectedFields))C("history_"+n,norm(fields[n]||"")===norm(type));
 C("history_document_exact",src.includes(A.history_structure.full_text)&&A.history_structure.fields===35&&A.history_structure.bytes===hashText(A.history_structure.full_text).bytes&&A.history_structure.git_blob===hashText(A.history_structure.full_text).git_blob&&A.history_structure.sha256===hashText(A.history_structure.full_text).sha256);
 C("terminal_fifth_not_assumed_inside_structure",!structure.includes("2+9*e")&&!structure.includes("q W 4"));
 C("no_history_constructor_claim",!code.includes("SelectedHistory.mk")&&!/^def .*SelectedHistory/m.test(code));


 const source35=sourceDeclarations(R.inputs.source35_source.content),edge=sourceDeclarations(R.inputs.first_edge_source.content),guarded=sourceDeclarations(R.inputs.guarded_source.content);
 const pNg=source35.find(d=>d.name==="three_nongrowing_fifth_columns"),pG=source35.find(d=>d.name==="growing_parent_fifth_column"),pEdge=edge.find(d=>d.name==="actual196_ten_four_surviving_parent_incoming_profile"),pGuard=guarded.find(d=>d.name==="actual196_five_two_three_zero_guarded_fifth_predecessor_profile");
 const interfaces={};for(const [role,d,count] of [["source35_nongrowing",pNg,22],["source35_growing",pG,16],["first_edge",pEdge,15],["guarded",pGuard,17]]){interfaces[role]={name:d.name,type:sig(d),pin:hashText(sig(d)),arguments:binders(sig(d))};C("provider_caller_count_"+role,binders(sig(d)).length===count);}
 C("source35_minimum_widths",sig(pNg).includes("(hW : 5 ≤ W)")&&sig(pG).includes("(hL : 5 ≤ L)"));
 C("first_edge_guard_preservation",sig(pEdge).includes("(hk : 0 < k)")&&sig(pEdge).includes("(hW : 5 ≤ W)")&&sig(pEdge).includes("(hwv : w ≤ v)"));
 C("guarded_all_five_guards",["(hdng : carry (columnSum d W) W = 0)","(hdhigh : carry (columnSum d W) (W-4) = 0)","(hnext5 : nextColumns (columnSum d W) W 4 = e+9*H)","(he : e ≤ 1)","(hHe : H ≤ e)"].every(s=>sig(pGuard).includes(s)));
 const b0=body(pub[0]),b1=body(pub[1]),nb0=norm(b0),nb1=norm(b1);
 C("four_same_canonical_admissibilities",(b0.match(/NormalizationBridge\.canonical_admissible/g)||[]).length===4&&["x","y","z","a"].every(r=>b0.includes("history."+r+"_canonical")));
 for(const [nm,expected] of [["hxl","carry (columnSum x W) 4 = 0"],["hxh","carry (columnSum x W) (W-4) = 0"],["hyl","carry (columnSum y W) 4 = 1"],["hyh","carry (columnSum y W) (W-4) = 0"],["hzl","carry (columnSum z W) 4 = 0"],["hzh","carry (columnSum z W) (W-4) = 0"]])C("fifth_carry_projection_"+nm,b0.includes("have "+nm+" : "+expected));
 C("ng_supplier_exact_same_rows",nb0.includes("(columnSum x W) (columnSum y W) (columnSum z W) W e (by omega) hx hy hz history.x_nongrowing history.y_nongrowing history.z_nongrowing hxl hxh hyl hyh hzl hzh"));
 C("three_full_joins_supply_fifth",nb0.includes("(history.x_join 4 (by omega)) (history.y_join 4 (by omega)) ((history.z_join 4 (by omega)).trans hq4) he"));
 C("same_parent_exact_w_zero",nb0.includes("(columnSum a (W-1)) (W-1) e 0 H (by omega) ha history.a_growing"));
 C("parent_real_cuts_and_join",nb0.includes("(by simpa only [Nat.mul_zero] using ha3) hal hah ((history.a_join 4 (by omega)).trans hx4)"));
 C("vacuous_w_one_condition_only",nb0.includes("he (by decide) history.H_bit (by intro hbad; omega)"));
 C("H_bound_preserved_by_w_zero",nb0.includes("by simpa only [Nat.add_zero] using hHe"));
 C("second_time_guard",sig(pub[1]).includes("(hk : 8 ≤ k)")&&!sig(pub[0]).includes("(hk :"));
 C("first_result_reused_once",nb1.includes("selected_source35_history_fifth_columns k W e H q z y x a hW history he hq4")&&(b1.match(/selected_source35_history_fifth_columns/g)||[]).length===1);
 C("first_edge_provider_called_once",(b1.match(/\.actual196_ten_four_surviving_parent_incoming_profile/g)||[]).length===1&&nb1.includes("k (W-1) 0 0 a (by omega) history.a_canonical (by omega)"));
 C("edge_fixed_bit_proofs",nb1.includes("(by decide) (by decide) (by decide) ha0 ha1"));
 C("single_actual_predecessor_witness",nb1.includes("obtain ⟨d,L,hcd,had,hL,hwidth,hjoin,hcases⟩")&&nb1.includes("d,L,hcd,had,hL,hwidth,hjoin,?_"));
 C("growing_alternative_not_eliminated",nb1.includes("exact Or.inl ⟨hdg,hdwidth,hdcols,hdlow,hdhigh⟩"));
 C("nongrowing_branch_same_width",nb1.includes("rcases hn with ⟨hdng,hdwidth,hd01,hrest⟩")&&nb1.includes("Or.inr ⟨hdwidth,hdng,hdcols,hdlow,hdhigh,hdnext4,hprofile⟩"));
 C("only_impossible_v_one_arms_removed",nb1.includes("have hbad : (0 : Nat) = 1 := hone.1")&&nb1.includes("have hbad : (0 : Nat) = 1 := hboth.1"));
 C("actual_reflected_cut4_projection",nb1.includes("have hdhigh4 : carry (columnSum d L) (L-4) = 0")&&nb1.includes("(List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hdhigh).2).2).2).2).1"));
 C("outgoing_fifth_from_same_join",nb1.includes("have hdnext4 : nextColumns (columnSum d L) L 4 = e+9*H := (hjoin 4 (by omega)).trans ha4"));
 C("guarded_supplier_on_same_d",nb1.includes("(k-1) L e H d (by omega) hcd (by omega) hd0 hd1 hd2 hd3 hdng hdhigh4 hdnext4 he hHe"));
 C("no_canonical_reselection",!b1.includes("canonical_exists")&&!b1.includes("iterPairs")&&!b1.includes("actual_predecessor"));


 const conclusion=d=>{const t=sig(d);return t.slice(t.indexOf(" :\n")+3).trim();};
 const guardConclusion=conclusion(pGuard);
 const sub={k:"(k-1)",W:"L",p:"pPrev",q:"qPrev",r:"rPrev"};
 const transported=guardConclusion.replace(/\b(k|W|p|q|r)\b/g,n=>sub[n]);
 const targetRaw=sig(pub[1]),tailStart=targetRaw.indexOf("8 ≤ L ∧");
 const targetTail=targetRaw.slice(tailStart).trim().slice(0,-2).trim();
 C("whole_guarded_conclusion_transport",tailStart>=0&&norm(transported)===norm(targetTail),{provider_pin:hashText(guardConclusion),transported_pin:hashText(transported),target_pin:hashText(targetTail)});
 const inverse=targetTail.replaceAll("(k-1)","__ORIGINAL_K__").replace(/\b(L|pPrev|qPrev|rPrev)\b/g,n=>({L:"W",pPrev:"p",qPrev:"q",rPrev:"r"})[n]).replaceAll("__ORIGINAL_K__","k");
 C("whole_guarded_conclusion_inverse",norm(inverse)===norm(guardConclusion));
 const outer=conclusion(pub[1]),firstConclusion=conclusion(pub[0]);
 const retainedFirst=outer.slice(0,outer.indexOf("∃ d :")).trim().replace(/∧$/,"").trim();
 C("all_nine_initial_facts_retained",norm(retainedFirst)===norm(firstConclusion));
 const gExpected="carry (columnSum d L) L = 1 ∧ L+1 = W-1 ∧ [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3] = [9,14,10,9] ∧ [carry (columnSum d L) 0,carry (columnSum d L) 1,carry (columnSum d L) 2,carry (columnSum d L) 3,carry (columnSum d L) 4] = [0,0,1,1,1] ∧ [carry (columnSum d L) L,carry (columnSum d L) (L-1),carry (columnSum d L) (L-2),carry (columnSum d L) (L-3),carry (columnSum d L) (L-4)] = [1,1,1,0,0]";
 C("entire_alternate_growing_profile",norm(targetRaw).includes(gExpected));
 for(const s of ["Canonical (orbit 196 (k-1)) d L","Admissible L (columnSum d L) ∧ 4 ≤ L","nextWidth (columnSum d L) L = W-1","∀ i : Nat, i < W-1 → nextColumns (columnSum d L) L i = columnSum a (W-1) i"])C("same_predecessor_frame_"+hashText(s).git_blob.slice(0,10),norm(targetRaw).includes(s));
 C("native_source_status_not_inferred",R.assessment.new_source_native_acceptance===false&&R.assessment.native_executions===0);
 C("reviewer_independence_disclosed",R.assessment.independent_of_source_author===true&&R.assessment.source_author==="/root/incoming_repair_gate"&&R.assessment.imported_first_edge_source_authored_by_reviewer===true);
 C("missing_original_supplier_preserved",deps.missing_original_supplier.authenticated_supplier===null&&deps.missing_original_supplier.known_source35_public_type_exposes_fifth===false&&R.assessment.actual_original81_terminal_fifth_supplier_authenticated===false);
 C("original_source35_not_imported",deps.original_source35.public_import_in_new_module===false&&!imports.some(x=>x.includes("P196Research82")));
 C("three_review_gaps_later_closed",R.assessment.prior_provider_source_review_gaps_closed_by==="54e4f8ae5f6d400ff5103bca2e5b47e60b1d1206");


 const sourceReports={};
 for(const role of ["source35_review","first_edge_review","guarded_review","chain_review","selection_review","fifth_review"]){const r=JSON.parse(R.inputs[role].content);sourceReports[role]=r;C("genuine_prior_report_"+role,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.blockers.length===0,{reviewed_commit:r.reviewed_commit,source:r.source});}
 for(const [role,d,namespace] of [["source35_review",pNg,"P196.Actual196NongrowthAdjacency.Source35FifthColumnConstraint"],["source35_review",pG,"P196.Actual196NongrowthAdjacency.Source35FifthColumnConstraint"],["first_edge_review",pEdge,"P196.Actual196NongrowthAdjacency.TenFourSurvivingParentIncomingProfile"],["guarded_review",pGuard,"P196.Actual196NongrowthAdjacency.FiveTwoThreeZeroGuardedCanonicalFifth"]])C("reviewed_exact_provider_type_"+d.name,sourceReports[role].full_public_types[namespace+"."+d.name]===sig(d).trim());
 C("old_guarded_gap_status_historically_retained",sourceReports.guarded_review.dependency_closure_source_review_complete===false&&sourceReports.guarded_review.eligible_for_native_gate===false);
 const expectedPairs={chain_review:"25bec8bc3fbcef2149eda931efb68f6bb835de6f",selection_review:"dc19d2a18da6e1c695e1c694a1e5be0e396eb1d5",fifth_review:"8bb77fa8a0a5b82ad34015cebb93fa76eda3e80b"};
 for(const [role,pair] of Object.entries(expectedPairs))C("current_provider_pair_"+role,sourceReports[role].reviewed_commit===pair&&sourceReports[role].source.commit===pair&&sourceReports[role].audit.commit===pair&&R.inputs[role].commit==="54e4f8ae5f6d400ff5103bca2e5b47e60b1d1206");
 const accepted=JSON.parse(R.inputs.source35_saved_acceptance.content),target=accepted.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.Source35FifthColumnConstraint");
 C("saved_acceptance_is_partial_not_whole",accepted.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&accepted.accepted_module_count===1&&accepted.accepted_endpoint_count===2&&accepted.full_cohort_native_acceptance===false);
 C("saved_source35_identity",accepted.identity.run_id===51958377667&&accepted.identity.job_id===160645782189&&accepted.identity.run_attempt===1);
 C("saved_source35_exact_source",target.source_bytes===R.inputs.source35_source.pin.bytes&&target.source_sha256===R.inputs.source35_source.pin.sha256&&target.explicit_imported_types===2);
 C("saved_source35_three_accepted_stages",target.stage_receipts.length===3&&target.stage_receipts.every(x=>x.status==="PASS")&&eq(target.stage_receipts.map(x=>x.name),["01-compile","01-replay","01-audit"]));
 C("saved_source35_standard_axioms",Object.values(target.observed_axioms).length===2&&Object.values(target.observed_axioms).every(xs=>xs.every(x=>["propext","Quot.sound","Classical.choice"].includes(x))));
 C("no_new_original_or_native_actions",R.assessment.new_original_requests===0&&R.assessment.native_executions===0&&R.assessment.intake_invocations===0&&R.assessment.binary_reads===0&&R.assessment.ref_mutations===0);
 const author=JSON.parse(R.docs["AUTHOR_STATIC_CHECKS.json"].content);C("author_counts_only_attributed",author.checks_passed===56&&author.checks_failed===0);
 const readback=JSON.parse(R.docs["PUBLICATION_READBACK.json"].content);
 C("author_full_readbacks_recorded",readback.count===13&&readback.readbacks.length===13&&readback.readbacks.every(x=>x.full_body_equal===true)&&Object.keys(R.docs).length+2===14);
 const canonicalApi=R.foundation_api.find(x=>x.name==="canonical_admissible"||x.fqn==="NormalizationBridge.canonical_admissible");
 C("canonical_admissible_actual_foundation",!!canonicalApi&&canonicalApi.signatures.every(x=>R.inputs.foundation.content.includes(x.text)));
 C("author_pair_to_final_docs_only",R.metadata.author_pair_to_final.too_large!==true&&eq(R.metadata.author_pair_to_final.files.map(x=>x.filename).sort(),Object.keys(R.docs).map(n=>R.identity.prefix+"/"+n).sort())&&R.metadata.author_pair_to_final.files.every(x=>x.status==="added"));
 const declarations=decls.map(d=>({name:d.name,kind:d.kind,private:d.private,text:hashText(d.text),signature:hashText(sig(d)),proof:hashText(body(d))}));
 return{schema:"p196-r134-source35-history-static-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,module,endpoints:names,imports,options,full_public_types:fullTypes,full_expanded_types:auditTypes,raw_public_types:rawTypes,raw_expanded_types:rawAuditTypes,type_pins:typePins,argument_order:orders,audit_applications:applications,history:{text:structure,pin:hashText(structure),fields},provider_interfaces:interfaces,transport:{substitution:sub,provider_conclusion:guardConclusion,transported_conclusion:transported,target_conclusion:targetTail,inverse,whitespace_normalized_equality:norm(transported)===norm(targetTail)},declarations,source_axiom_commands:prints,audit_axiom_commands:auditPrints,native_executions:0,original_requests:0};
}

