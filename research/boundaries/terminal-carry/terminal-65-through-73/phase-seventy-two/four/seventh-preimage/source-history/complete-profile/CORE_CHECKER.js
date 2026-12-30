function sha256Text(t){const s=unescape(encodeURIComponent(t)),a=Array.from(s,c=>c.charCodeAt(0)),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const L=n*8;for(let i=7;i>=0;i--)a.push(i>=4?Math.floor(L/2**(8*i))&255:(L>>>(8*i))&255);const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<a.length;o+=64){for(let j=0;j<16;j++)w[j]=(a[o+4*j]<<24)|(a[o+4*j+1]<<16)|(a[o+4*j+2]<<8)|a[o+4*j+3];for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Text(raw)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function contract(t){const ms=Array.from(t.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|structure|inductive|elab|instance)\s+(?:"([^"]+)"|([A-Za-z0-9_'.]+))/gm));return{declarations:ms.map((m,i)=>{let b=t.slice(m.index,ms[i+1]?.index??t.length),a=b.indexOf("\n#print axioms");if(a>=0)b=b.slice(0,a);b=b.trimEnd();const p=b.indexOf(" := by"),v=b.indexOf(" := ");return{name:m[2]||m[3],kind:m[1],header:p>=0?b.slice(0,p):v>=0?b.slice(0,v):b};}),imports:t.split("\n").filter(x=>x.startsWith("import ")),options:t.split("\n").filter(x=>x.startsWith("set_option ")),audits:t.split("\n").filter(x=>x.startsWith("#print axioms "))};}

function leanMask(text){
 let out=text.split(""),i=0,depth=0,str=false;
 while(i<text.length){
  if(depth){if(text.slice(i,i+2)==="/-"){out[i]=" ";out[i+1]=" ";i+=2;depth++;continue;}if(text.slice(i,i+2)==="-/"){out[i]=" ";out[i+1]=" ";i+=2;depth--;continue;}if(text[i]!=="\n")out[i]=" ";i++;continue;}
  if(str){if(text[i]==="\\"){out[i]=" ";i++;if(i<text.length&&text[i]!=="\n")out[i]=" ";i++;continue;}if(text[i]==='"'){str=false;out[i]=" ";i++;continue;}if(text[i]!=="\n")out[i]=" ";i++;continue;}
  if(text.slice(i,i+2)==="/-"){out[i]=" ";out[i+1]=" ";i+=2;depth=1;continue;}
  if(text.slice(i,i+2)==="--"){while(i<text.length&&text[i]!=="\n"){out[i]=" ";i++;}continue;}
  if(text[i]==='"'){str=true;out[i]=" ";i++;continue;}
  i++;
 }
 return out.join("");
}
function leanCommands(raw){
 const mask=leanMask(raw),lines=[];let off=0;
 for(const line of mask.split("\n")){
  if(/^(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|elab|instance|class|axiom|opaque|constant|initialize|syntax|macro|macro_rules|def_rules|example|import|namespace|section|end|open|export|variable|variables|set_option|attribute|#print|#check)\b/.test(line)) lines.push({start:off,masked:line,raw:raw.slice(off,off+line.length)});
  off+=line.length+1;
 }
 return lines;
}
function namedContract(raw,row){
 const h=row.full_type||row.header;
 if(typeof h!=="string"||!h.trim())throw Error("blank header "+row.name);
 let positions=[];let cursor=raw.indexOf(h);while(cursor>=0){const endChar=raw[cursor+h.length]||"";if(!(/[A-Za-z0-9_\x27.]$/.test(h)&&/[A-Za-z0-9_\x27.]/.test(endChar)))positions.push(cursor);cursor=raw.indexOf(h,cursor+1);}let start=positions[0]??-1;
 if(start<0)return {error:"header absent",name:row.name,module:row.module,header:h.slice(0,200)};
 if(positions.length>1)return {error:"ambiguous header",name:row.name,module:row.module};
 const cs=leanCommands(raw);
 const next=cs.find(x=>x.start>start);
 const end=next?next.start:raw.length;
 let block=raw.slice(start,end).trimEnd()+"\n";
 if(!block.trim()||!block.startsWith(h))throw Error("bad extract "+row.name);
 return {start,end:start+block.length,full:block};
}
function preparePhase72(input,helpers){
  const {textPin,equal,contract,leanCommands,namedContract}=helpers;
  const {parent,subjects,registry,selection,consumption}=input;
  const checks=[];
  const check=(label,ok,detail=null)=>{checks.push({label,pass:!!ok,...(detail===null?{}:{detail})});if(!ok)throw Error(label+" "+JSON.stringify(detail));};
  const corePin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
  const consumed=new Set(consumption.consumed_source_ids);
  const reg=new Map(registry.map(x=>[x.module,x]));
  const selected=new Map(selection.subjects.map(x=>[x.module,x]));
  const ownSet=new Set(subjects.map(x=>x.module));
  const qualification=(row)=>{
    const r=reg.get(row.module),s=selected.get(row.module);
    if(r){check("canonical accepted source "+row.module,equal(row.source,r.source));
      return {status:"ACCEPTED1006_RESTORE_ONLY",qualification:"Canonical1006 exact source/object/provider; restore-only, no replay."};}
    if(s){check("frozen58 selected source "+row.module,equal(row.source,s.source));
      return {status:"SELECTED_NATIVE58_OUTCOME_UNKNOWN_NO_ACCEPTANCE_CLAIM",qualification:"Exact frozen73 source identity. Original58 is active; no individual outcome or acceptance is inferred.",selection_index:selection.subjects.findIndex(t=>t.module===row.module),prior_disposition:s.status};}
    return {status:ownSet.has(row.module)?"SOURCE_ONLY_NEW_OUTSIDE_NATIVE58":"SOURCE_ONLY_PARENT_OUTSIDE_NATIVE58",qualification:"Exact source-only body outside frozen73; no invocation or acceptance claimed."};
  };
  const cone=parent.recursive_import_cone.map(x=>({...x,previous_api_status:x.status,...qualification(x)}));
  for(const s of subjects)cone.push({module:s.module,source:s.source,imports:s.imports,...qualification(s)});
  const map=new Map(cone.map(x=>[x.module,x]));
  check("recursive module uniqueness",map.size===cone.length);
  for(const row of cone){
    for(const im of row.imports)check("resolved import "+row.module+" -> "+im,map.has(im)||["Lean","Std"].includes(im));
    if(!reg.has(row.module))check("pending identity absent consumed "+row.module,!consumed.has(row.source.git_blob));
  }
  const seen=new Set(),visiting=new Set(),order=[];
  const visit=m=>{if(seen.has(m))return;check("acyclic visit "+m,!visiting.has(m));visiting.add(m);for(const im of map.get(m).imports)if(map.has(im))visit(im);visiting.delete(m);seen.add(m);order.push(m);};
  for(const s of subjects)visit(s.module);
  check("exact recursive cone",seen.size===cone.length);
  const edges=order.flatMap(m=>map.get(m).imports.map(to=>({from:m,to})));
  const whole=parent.whole_sources.map(x=>({...x,previous_api_status:x.status,...qualification(x)}));
  for(const s of subjects)whole.push({module:s.module,source:s.source,imports:s.imports,full_source:s.full_source,...qualification(s),byte_provenance:"Root exact immutable source blob; no amendment."});
  const wm=new Map(whole.map(x=>[x.module,x]));
  check("whole-source uniqueness",wm.size===whole.length);
  for(const row of whole){
    check("whole source bytes/SHA/Git "+row.module,equal(textPin(row.full_source),corePin(row.source)));
    check("whole source matches cone "+row.module,equal(map.get(row.module).source,row.source));
    check("whole source imports "+row.module,equal(contract(row.full_source).imports.map(x=>x.slice(7).trim()),row.imports));
  }
  const own=[];
  for(const s of subjects){
    const c=contract(s.full_source),ns=s.full_source.match(/^namespace ([^\n]+)/m)[1];
    check("own imported source metadata "+s.module,equal(c.imports.map(x=>x.slice(7).trim()),s.imports));
    check("own options "+s.module,equal(c.options,s.options));
    check("own audits "+s.module,equal(c.audits,s.literal_ordered_audits));
    check("own forbidden proof placeholders "+s.module,!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(s.full_source.replace(/^#print axioms .+$/gm,"")));
    for(const d of c.declarations){
      let header=d.header;
      if(d.kind==="structure")header=header.split(" : Prop where")[0]+" : Prop";
      else if(header.includes(" :="))header=header.slice(0,header.indexOf(" :="));
      const row={module:s.module,name:d.name,qualified_name:ns+"."+d.name,kind:d.kind,visibility:header.startsWith("private ")?"private":"public",full_type:header,source:s.source,status:map.get(s.module).status};
      const e=namedContract(s.full_source,row);check("own declaration extracted "+row.qualified_name,!e.error,e.error||null);
      own.push({...row,full_declaration:e.full,source_start_utf16:e.start,declaration_identity:{...textPin(e.full),kind:"VIRTUAL_CONTENT_ID_FULL_BODY_EMBEDDED"}});
    }
    for(const a of s.audits)check("own audit target "+a,own.some(d=>d.module===s.module&&d.qualified_name===a&&d.visibility==="public"));
  }
  const inherited=[],keys=new Set();
  for(const old of [...parent.retained_defining_contracts,...parent.own_declarations]){
    const key=old.module+"|"+old.qualified_name;
    if(keys.has(key)){const existing=inherited.find(x=>x.module+"|"+x.qualified_name===key);check("duplicate exact retained contract "+key,existing.full_declaration.trimEnd()===old.full_declaration.trimEnd());continue;}
    keys.add(key);const src=wm.get(old.module);check("retained whole source present "+key,!!src);
    check("retained source identity "+key,equal(corePin(src.source),corePin(old.source)));
    const body=old.full_declaration;
    check("retained nonblank declaration "+key,typeof body==="string"&&body.trim().length>1);
    check("retained exact full body "+key,src.full_source.includes(body.trimEnd()));
    check("retained exact header "+key,typeof old.full_type==="string"&&src.full_source.includes(old.full_type)&&body.startsWith(old.full_type));
    if(old.declaration_identity)check("retained body identity "+key,equal(textPin(body),corePin(old.declaration_identity)));
    inherited.push({...old,previous_api_status:old.status,status:map.get(old.module).status,current_scope_qualification:map.get(old.module).qualification});
  }
  for(const row of parent.accepted_external_import_boundary)check("full accepted provider record "+row.module,equal(row,reg.get(row.module)));
  const accepted=order.filter(m=>reg.has(m)).map(m=>reg.get(m));
  const pending=order.filter(m=>!reg.has(m)&&!ownSet.has(m)).map(m=>map.get(m));
  const binders=header=>{const first=header.indexOf("(m y v z"),last=header.indexOf(" : Prop",first);const text=header.slice(first,last);return [...text.matchAll(/\(([^():]+?)\s*:\s*(Fin\s+\d+|Nat)\)/g)].flatMap(m=>m[1].trim().split(/\s+/).map(name=>({name,type:m[2].replace(/\s+/g," ")})));};
  const oldProf=parent.own_declarations.find(x=>x.name==="OriginalProfile"&&x.module.endsWith("Actual"));
  const newProf=own.find(x=>x.name==="OriginalProfile");
  const oldBs=binders(oldProf.full_type),newBs=binders(newProf.full_type);
  check("old witness count95",oldBs.length===95);
  check("new witness count97",newBs.length===97);
  for(let i=0;i<95;i++)check("retained witness "+i,equal(oldBs[i],newBs[i]),oldBs[i]);
  check("two new witnesses",equal(newBs.slice(95),[{name:"p72",type:"Nat"},{name:"C72",type:"Fin 2"}]));
  const newName="caps_phase57_five_seventeen_four69two_seventh72_profile";
  const newCall=own.find(x=>x.name===newName),oldCall=parent.own_declarations.find(x=>x.name==="caps_phase57_five_seventeen_four69two_sixth73_profile");
  const premise=d=>d.full_type.slice(d.full_type.indexOf("\n    (width"),d.full_type.indexOf(" :\n    ∃"));
  check("unchanged original caller premises",premise(newCall)===premise(oldCall));
  const exist=d=>[...d.full_type.slice(d.full_type.indexOf("∃"),d.full_type.indexOf("\n      OriginalProfile")).matchAll(/∃\s+([^:]+?)\s*:\s*(Fin\s+\d+|Nat),/g)].flatMap(m=>m[1].trim().split(/\s+/).map(name=>({name,type:m[2].replace(/\s+/g," ")})));
  check("caller existential tuple97",equal(exist(newCall),newBs));
  const priorTail=newProf.full_declaration.match(/prior : Terminal73TenSixthIncoming\.OriginalProfile ([\s\S]*?)\n  columns/)[1].trim().split(/\s+/);
  check("full prior tuple exact",equal(priorTail,["width","rows","base",...oldBs.map(x=>x.name)]));
  const tuples=[...newCall.full_declaration.matchAll(/⟨([^⟨⟩]+)⟩/g)].map(m=>m[1].split(",").map(s=>s.trim()));
  check("caller extracts all95 old witnesses",equal(tuples[0],[...oldBs.map(x=>x.name),"old"]));
  check("caller obtains same two additions",equal(tuples[1],["p72","C72","profile"]));
  check("caller returns all97 witnesses",equal(tuples[2],[...newBs.map(x=>x.name),"profile"]));
  return {checks,subjects,cone,whole,own,inherited,accepted,pending,order,edges,old_witnesses:oldBs,new_witnesses:newBs};
}
function runPhase72Static(input){return preparePhase72(input,{textPin,equal,contract,leanCommands,namedContract});}
