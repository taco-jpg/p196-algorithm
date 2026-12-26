function verifyImmediateSixteenIncoming(files) {
const sha1=function sha1Binary(b){
 const len=b.length, size=Math.ceil((len+9)/64)*64, data=new Uint8Array(size);
 for(let i=0;i<len;i++)data[i]=b.charCodeAt(i)&255;
 data[len]=128;const bits=len*8,hi=Math.floor(bits/4294967296),lo=bits>>>0;
 for(let j=0;j<4;j++){data[size-8+j]=(hi>>>(24-8*j))&255;data[size-4+j]=(lo>>>(24-8*j))&255;}
 let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
 const rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,w=new Uint32Array(80);
 for(let p=0;p<size;p+=64){for(let t=0;t<16;t++)w[t]=((data[p+4*t]<<24)|(data[p+4*t+1]<<16)|(data[p+4*t+2]<<8)|data[p+4*t+3])>>>0;
 for(let t=16;t<80;t++)w[t]=rot(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
 let a=h0,b1=h1,c=h2,d=h3,e=h4;
 for(let t=0;t<80;t++){let f,k;if(t<20){f=(b1&c)|((~b1)&d);k=0x5a827999;}else if(t<40){f=b1^c^d;k=0x6ed9eba1;}else if(t<60){f=(b1&c)|(b1&d)|(c&d);k=0x8f1bbcdc;}else{f=b1^c^d;k=0xca62c1d6;}
 const tmp=(rot(a,5)+f+e+k+w[t])>>>0;e=d;d=c;c=rot(b1,30);b1=a;a=tmp;}
 h0=(h0+a)>>>0;h1=(h1+b1)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;}
 return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
};
const maskLean=function maskLean(s){
 let out="",i=0,depth=0,inString=false,escape=false;
 while(i<s.length){
  if(depth){
   if(s.startsWith("/-",i)){out+="  ";i+=2;depth++;continue;}
   if(s.startsWith("-/",i)){out+="  ";i+=2;depth--;continue;}
   out+=s[i]==="\n"?"\n":" ";i++;continue;
  }
  if(inString){
   const c=s[i];out+=c==="\n"?"\n":" ";i++;
   if(escape){escape=false;continue;}
   if(c==="\\"){escape=true;continue;}if(c==='"')inString=false;
   continue;
  }
  if(s.startsWith("/-",i)){out+="  ";i+=2;depth=1;continue;}
  if(s.startsWith("--",i)){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}continue;}
  if(s[i]==='"'){out+=" ";i++;inString=true;continue;}
  out+=s[i++];
 }
 if(out.length!==s.length)throw Error("Mask offsets");
 return out;
};
const parse=function parse(source){
 const ns=[...source.matchAll(/^namespace\s+(\S+)/gm)].map(m=>m[1])[0];
 const out=[];
 for(const m of source.matchAll(/^theorem\s+([A-Za-z0-9_']+)/gm)){
  const p=source.indexOf(":=",m.index);if(p<0)throw Error("No proof "+m[1]);
  const decl=source.slice(m.index,p).trimEnd();let pos=("theorem "+m[1]).length;const args=[];
  while(true){while(/\s/.test(decl[pos]||"")&&pos<decl.length)pos++;if(decl[pos]!=="(")break;
   let start=++pos,depth=1;while(depth&&pos<decl.length){if(decl[pos]==="(")depth++;if(decl[pos]===")")depth--;pos++;}
   const binder=decl.slice(start,pos-1);const sep=binder.indexOf(":");if(sep<0)throw Error("Bad binder "+binder);
   args.push(...binder.slice(0,sep).trim().split(/\s+/));
  }
  out.push({name:m[1],qualified:ns+"."+m[1],declaration:decl,arguments:args,explicit_argument_count:args.length});
 }
 return{module:ns,imports:[...source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),endpoints:out};
};
const fullHeader=function fullHeader(s,name){const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(s);if(!m)throw Error("Missing "+name);const end=s.indexOf(":= by",m.index);if(end<0)throw Error("Missing body "+name);return s.slice(m.index,end).trimEnd();};
const git=s=>{const b=unescape(encodeURIComponent(s));return sha1("blob "+b.length+"\0"+b);};
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
const check=(name,pass,details)=>{checks.push({name,pass:!!pass,details});if(!pass)throw Error(name);};
const pins={source:"9bb381b8c6da9ebdaf727bcabbcf83e9ad49fa14",api:"d875a01c3919e100830718078824e346d45f093a",audit:"4828ad3c1d96ebe6e6f030687da8972278a56648",types:"2f208b4184a48dbecc458a9c599f2884623ac82e",inverse:"a19f558a8abbcc9e937934be989bc8a84ea9553e",generic_partial:"6b4b366c89a33aaa4fd79bbfc5c2868988bc2492",parent:"8aafbc38a4a868405e240fc26405f51f18c2a120",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",index:"be92b431e8c1f24e94aed63435c91c4ad6f2d52a"};
const identities=Object.entries(pins).map(([role,sha])=>({role,expected:sha,actual:git(files[role]),bytes:unescape(encodeURIComponent(files[role])).length}));
check("nine immutable identities",identities.every(x=>x.expected===x.actual),identities);
const src=files.source,api=JSON.parse(files.api),iv=JSON.parse(files.inverse),parsed=parse(src);
check("module and sole direct parent import",parsed.module===api.module&&equal(parsed.imports,api.direct_imports.map(x=>x.module)),parsed.imports);
check("full14/12 endpoint count and order",equal(parsed.endpoints.map(x=>[x.name,x.explicit_argument_count]),api.endpoints.map(x=>[x.name,x.explicit_arguments]))&&equal(parsed.endpoints.map(x=>x.explicit_argument_count),[14,12]));
check("API full statements and argument order",parsed.endpoints.every((x,i)=>x.declaration===api.endpoints[i].full_type&&equal(x.arguments,api.endpoints[i].argument_order)));
const typeHeaders=[...files.types.matchAll(/^theorem /gm)].map((m,i,a)=>files.types.slice(m.index,a[i+1]?.index??files.types.length).trim());
check("type-only full statements",equal(typeHeaders,parsed.endpoints.map(x=>x.declaration)));
const auditEntries=[...files.audit.matchAll(/^example\b/gm)].map((m,i,a)=>{
 const end=files.audit.indexOf(":=",m.index);const rest=files.audit.slice(end+2,a[i+1]?.index??files.audit.indexOf("#print",end));
 return{header:files.audit.slice(m.index,end).trimEnd(),application:rest.trim().replace(/\s+/g," ")};});
check("imported examples full literal statements",auditEntries.length===2&&auditEntries.every((x,i)=>x.header===parsed.endpoints[i].declaration.replace(/^theorem \S+/,"example")));
check("imported calls unspecialized full argument lists",auditEntries.every((x,i)=>x.application===[parsed.endpoints[i].name,...parsed.endpoints[i].arguments].join(" ")),auditEntries);
check("two source and two imported axiom prints",equal([...src.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),parsed.endpoints.map(x=>x.name))&&equal([...files.audit.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),parsed.endpoints.map(x=>x.qualified)));
const apply=(s,stages,reverse=false)=>{const trace=[];for(const st of reverse?[...stages].reverse():stages){const a=reverse?st.after:st.before,b=reverse?st.before:st.after,p=st.position;if(s.slice(p,p+a.length)!==a)throw Error("positioned inverse");const old=git(s);s=s.slice(0,p)+b+s.slice(p+a.length);trace.push({position:p,beforeCharacters:a.length,afterCharacters:b.length,beforeGit:old,afterGit:git(s)});}return{text:s,trace};};
const fw=apply(files.generic_partial,iv.whole_source.stages),rv=apply(src,iv.whole_source.stages,true);
check("whole source forward and inverse",fw.text===src&&rv.text===files.generic_partial,{forward:fw.trace,inverse:rv.trace});
check("5303-character generic prefix exact",src.slice(0,5303)===files.generic_partial.slice(0,5303)&&iv.whole_source.stages[0].position===5303);
const pn="actual196_residual_growing_bounded_incoming_support",ph=fullHeader(files.parent,pn);
const hf=apply(ph,iv.parent_header.stages),hb=apply(parsed.endpoints[1].declaration,iv.parent_header.stages,true);
check("parent full statement and reversible two-stage extension",ph===iv.parent_header.before&&hf.text===parsed.endpoints[1].declaration&&hf.text===iv.parent_header.after&&hb.text===ph,{forward:hf.trace,inverse:hb.trace});
const pa=parse(files.parent).endpoints.find(x=>x.name===pn).arguments;
check("all12 caller inputs without new premise",equal(pa,parsed.endpoints[1].arguments)&&ph.slice(ph.indexOf("\n"),ph.indexOf(" :\n"))===parsed.endpoints[1].declaration.slice(parsed.endpoints[1].declaration.indexOf("\n"),parsed.endpoints[1].declaration.indexOf(" :\n")));
const actual=src.slice(src.indexOf("theorem "+parsed.endpoints[1].name)),tuples=[...actual.matchAll(/(?:obtain|refine)\s+⟨([^⟩]+)⟩/g)].map(m=>m[1].split(",").map(x=>x.trim()));
check("actual tuple sizes48/48/9/9/32/33",equal(tuples.map(x=>x.length),[48,48,9,9,32,33]),tuples);
check("47 outer bindings returned plus growing function extension",equal(tuples[0],iv.tuple_bindings.outer_before)&&equal(tuples[1],iv.tuple_bindings.outer_after)&&equal(tuples[0].slice(0,-1),tuples[1].slice(0,-1))&&tuples[0].at(-1)==="hGrow"&&tuples[1].at(-1)==="?_");
check("eight growing facts retained plus older function extension",equal(tuples[2].slice(0,-1),tuples[3].slice(0,-1))&&tuples[2].at(-1)==="hOlder"&&tuples[3].at(-1)==="?_");
check("nine older witnesses and23 old facts all returned",equal(tuples[4],iv.tuple_bindings.older_before)&&equal(tuples[5],iv.tuple_bindings.older_after)&&equal(tuples[4],tuples[5].slice(0,-1)));
check("parent called once with original12 arguments",(actual.match(new RegExp("\\b"+pn+"\\b","g"))||[]).length===1&&actual.includes(pn+"\n      "+pa.join(" ")));
check("bG/qG/sG guards remain nested",["intro hbG","hGrow hbG","intro hqG","hOlder hqG","intro hsG"].every(x=>actual.includes(x))&&["(carry b B = 1 →","(carry q Q = 1 →","(carry s S = 1 →"].every(x=>parsed.endpoints[1].declaration.includes(x)));
const pc=files.parent.slice(files.parent.indexOf("def OuterSevenIncomingGrowthCases"),files.parent.indexOf("private theorem nongrowth_outer_exact"));
check("parent cases retain sG16 versus two sNG alternatives",/carry s S = 1[\s\S]*s 0 = 16[\s\S]*R = S\+1/.test(pc)&&(pc.match(/carry s S = 0/g)||[]).length===2,pc.trim());
check("same u/t/s widths and full joins supply new generic theorem",actual.includes("u t s U T S hu ht hs hwUT hut hwTS hts hs0")&&actual.includes("exact hFirst.2.1")&&(actual.match(/have hsNG : carry s S = 0/g)||[]).length===2);
const privateDecl=(s,n)=>{const p=s.indexOf("private theorem "+n);if(p<0)throw Error(n);const rest=s.slice(p),m=/\n(?:private theorem|\/--|theorem) /.exec(rest.slice(1));return(m?rest.slice(0,m.index+1):rest).trim();};
const oldNG=privateDecl(files.parent,"nongrowth_outer_exact").replace(/\bnongrowth_outer_exact\b/g,"nongrowth_outer_linear").replace(/\bhs\b/g,"hu").replace(/\bs\b/g,"u").replace(/\bS\b/g,"U");
check("nongrowth identity exact after local parent renames",oldNG===privateDecl(src,"nongrowth_outer_linear"));
const ng16=[],ng8=[],g8=[],g8Weak=[],outer=[];
for(let x=0;x<=18;x++){outer.push({x,y:x+1-10*Math.floor(x/10)});for(let h=0;h<=1;h++){if(2*x+h===16)ng16.push({x,h});if(2*x+h===8)ng8.push({x,h});if(8+10*Math.floor(x/10)===x+1){g8Weak.push({x,h});if(Math.floor((x+h)/10)===1)g8.push({x,h});}}}
check("independent growing outer scalar upper bound10",outer.length===19&&outer.every(x=>x.y>=0&&x.y<=10),outer);
check("independent NG16 yields8 high0",equal(ng16,[{x:8,h:0}]),ng16);
check("independent NG8 yields4 high0",equal(ng8,[{x:4,h:0}]),ng8);
check("independent G8 with backward quotient yields17",equal(g8,[{x:17,h:0},{x:17,h:1}]),g8);
check("necessary backward quotient retained",g8Weak.some(x=>x.x===7)&&src.includes("huHigh huBack huEmit"),g8Weak);
check("three low entry cuts computed exactly",Math.floor(8/10)===0&&Math.floor(4/10)===0&&Math.floor(17/10)===1);
const fn=["carry_bounded","folded_carry_transition","folded_emission_no_overflow","next_column_overflow_outer"];
check("identities public in pinned accepted Foundation",fn.every(n=>new RegExp("^theorem "+n+"\\b","m").test(files.foundation)),fn);
check("width orientations use exact nextWidth",files.foundation.includes("if carry q L = 0 then L else L + 1")&&src.includes("using hwUT.symm")&&src.includes("using hwTS")&&src.includes("using hwUT"));
const forbidden=[...maskLean(src).matchAll(/\b(?:sorry|admit|axiom|native_decide|unsafe|elab|run_cmd|run_elab|run_meta)\b|#(?:eval|reduce)/g)].map(x=>x[0]);
check("ordinary source has no forbidden construct",forbidden.length===0,forbidden);
check("generic contains full original14 premises",parsed.endpoints[0].arguments.join(" ")==="u t s U T S hu ht hs hwUT hut hwTS hts hs0");
check("source/API remain native-pending",src.includes("SOURCE_ONLY_NATIVE_PENDING")&&api.status==="SOURCE_ONLY_NATIVE_PENDING");
return{schema:"p196-independent-immediate-sixteen-source-peer-mechanical-v1",status:"SOURCE_REVIEW_PASS_NATIVE_PENDING",checks_count:checks.length,checks,parsed,scalar:{ng16,ng8,g8,g8Weak,outer},actions:{native:0,accepted_proof_replay:0,old_census:0,provider_log:0,binary_payload:0,ref_mutation:0}};
}