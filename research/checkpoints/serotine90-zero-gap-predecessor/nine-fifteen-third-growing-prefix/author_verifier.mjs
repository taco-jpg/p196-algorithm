function verifyThirdGrowthAuthor(files) {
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
},fullHeader=function fullHeader(s,name){const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(s);if(!m)throw Error("Missing "+name);const end=s.indexOf(":= by",m.index);if(end<0)throw Error("Missing body "+name);return s.slice(m.index,end).trimEnd();},parse=function parse(source){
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
},mask=function maskLean(s){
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
const git=s=>{const b=unescape(encodeURIComponent(s));return sha1("blob "+b.length+"\0"+b);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
const check=(name,pass,detail)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
const iv=JSON.parse(files.inverse),gp=parse(files.source),ap=parse(files.actual_source),ga=JSON.parse(files.generic_api),aa=JSON.parse(files.actual_api),data=JSON.parse(files.scalar_data);
for(const st of iv.stages){check("whole creation and inverse "+st.role,st.before===""&&st.after===files[st.role]&&git(st.before)===st.before_blob&&git(st.after)===st.after_blob,{after:st.after_blob,bytes:unescape(encodeURIComponent(st.after)).length});}
check("full32 generic and12 actual endpoints",gp.endpoints.length===1&&ap.endpoints.length===1&&gp.endpoints[0].explicit_argument_count===32&&ap.endpoints[0].explicit_argument_count===12);
for(const [kind,p,a] of [["generic",gp,ga],["actual",ap,aa]]){
 check(kind+" exact complete API",a.source===git(files[kind==="generic"?"source":"actual_source"])&&a.module===p.module&&a.endpoints[0].full_type===p.endpoints[0].declaration&&eq(a.endpoints[0].argument_order,p.endpoints[0].arguments));
 const au=files[kind+"_audit"],i=au.indexOf("example"),j=au.indexOf(":= by",i);
 check(kind+" exact full imported audit",au.slice(i,j).trimEnd()===p.endpoints[0].declaration.replace(/^theorem \S+/,"example")&&au.includes("exact "+p.endpoints[0].name+" "+p.endpoints[0].arguments.join(" ")));
 check(kind+" source/audit axiom commands",[files[kind==="generic"?"source":"actual_source"],au].every(s=>s.includes("#print axioms "+p.endpoints[0].name)));
 const forbidden=[...mask(files[kind==="generic"?"source":"actual_source"]).matchAll(/\b(?:sorry|admit|axiom|native_decide|unsafe|elab|run_cmd|run_meta|by_contra|congrArg2)\b|#eval/g)].map(x=>x[0]);check(kind+" ordinary source without forbidden constructs",forbidden.length===0,forbidden);
}
check("generic Foundation-only direct import",eq(gp.imports,["P196.Foundations.LychrelDigitSums"])&&ga.direct_imports[0].source==="8a865176625283648a8a20dd2411ed77670eb0a2");
check("actual exact two source imports",eq(ap.imports,aa.direct_imports.map(x=>x.module))&&aa.direct_imports[0].source==="a9c0408dc9dc4928558a988eae2da317598cec3e"&&aa.direct_imports[1].source===git(files.source));
const ph=fullHeader(files.parent,"actual196_residual_outer_five_two_growth_places");
let f=ph;const traces=[];for(const st of iv.parent_header.stages){if(f.slice(st.position,st.position+st.before.length)!==st.before)throw Error("header span");f=f.slice(0,st.position)+st.after+f.slice(st.position+st.before.length);traces.push(git(f));}
let b=ap.endpoints[0].declaration;for(const st of [...iv.parent_header.stages].reverse()){if(b.slice(st.position,st.position+st.after.length)!==st.after)throw Error("header inverse span");b=b.slice(0,st.position)+st.before+b.slice(st.position+st.after.length);}
check("complete parent header rename-plus-append forward/inverse",ph===iv.parent_header.before&&f===ap.endpoints[0].declaration&&f===iv.parent_header.after&&b===ph,{stageGit:traces});
const parentArgs=parse(files.parent).endpoints.find(x=>x.name==="actual196_residual_outer_five_two_growth_places").arguments;
check("all original12 actual caller arguments retained",eq(parentArgs,ap.endpoints[0].arguments));
const actualBody=files.actual_source.slice(files.actual_source.indexOf(" := by\n")+7),tuples=[...actualBody.matchAll(/(?:obtain|refine)\s+⟨([^⟩]+)⟩/g)].map(m=>m[1].split(",").map(x=>x.trim()));
check("all85 parent witness/fact bindings returned",tuples[0].length===85&&tuples[1].length===86&&eq(tuples[0],iv.retained_actual_bindings)&&eq(tuples[0],tuples[1].slice(0,-1)),tuples.slice(0,2));
check("no new caller ancestor/age/clock; guarded result explicit",files.actual_source.includes("intro hbNG hpNine hsNG hpThird")&&ap.endpoints[0].declaration.endsWith("carry t 4 = 0 ∧ carry t (T-4) = 1)")&&files.actual_source.includes("hPlaces hbNG hpNine"));
check("actual existing uG/tNG/sNG case internally selected",files.actual_source.includes("have hsG : carry s S = 1 := hFirst.1")&&files.actual_source.includes("obtain ⟨_, hs0, hSR, htNG, ht0, hTS, huG, hu0, hTU⟩ := hThird"));
check("actual p3nine selects exact b3fourteen support",files.actual_source.includes("rcases hLast with ⟨hpFour, _⟩ | ⟨_, hProfile⟩")&&files.actual_source.includes("⟨hProfile.2.1, hProfile.2.2.1, hProfile.2.2.2.1⟩"));
check("actual all six finite join transports retained",["using hut","using hts","using hsr","using hrq","using hqa","using hab"].every(s=>files.actual_source.includes(s)));
check("actual generic call uses returned U>=4 and SAME seven rows",files.actual_source.includes("u t s r q a b U hU4 hu")&&files.actual_source.includes("⟨hu0, ht0, hs0, hr0, hq0, ha0, hb0⟩ hbOne hbTwo hbThree"));
const split=s=>{const out=[];let depth=0,k=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;if(")]}".includes(s[i]))depth--;if(s[i]==="∧"&&depth===0){out.push(s.slice(k,i).trim());k=i+1;}}out.push(s.slice(k).trim());return out;};
const result=gp.endpoints[0].declaration.slice(gp.endpoints[0].declaration.indexOf(":\n")+2),fields=split(result);
check("generic result has28 complete fields",fields.length===28,fields);
const tail=iv.parent_header.stages[1].after;let retained=result;for(const [v,W] of [["a","A"],["q","Q"],["r","R"],["s","S"],["t","T"]]){const from="carry "+v+" (("+ (v==="a"?"U+2":"U+1") +")-4)";retained=retained.replaceAll(from,"carry "+v+" ("+W+"-4)");}
const appended=tail.slice(tail.indexOf("p 3 = 9 →")+9).trim().slice(0,-1).trim(),norm=s=>s.replace(/\s+/g," ").trim();
check("all28 physical result fields transported unchanged to actual widths",norm(retained)===norm(appended));
const scalarRun=eval("("+files.scalar_code+")")();check("reproducible fixed four-column scalar data",eq(scalarRun,data));
check("only eight local prefixes; no full width or centre completion",data.u.length===8&&eq(data.layerCounts,{a:1,q:2,r:3,s:4,t:5,u:8})&&data.actions.census===false,data.layerCounts);
const expected={a:[1,2,8,17],q:[10,10,7,9],r:[5,5,3,9],s:[2,12,11,9],t:[1,6,5,9]},ports={a:[1,0],q:[0,1],r:[0,1],s:[1,0],t:[0,1]};
check("all eight prefixes satisfy every forced row coefficient",data.u.every(p=>Object.entries(expected).every(([k,v])=>eq(p[k].row,v))),expected);
check("all eight prefixes satisfy u alternatives",data.u.every(p=>[5,14].includes(p.u.row[1])&&[0,9].includes(p.u.row[2])&&[9,18].includes(p.u.row[3])));
check("all eight prefixes satisfy all ten central-facing cut4 facts",data.u.every(p=>Object.entries(ports).every(([k,v])=>p[k].low[4]===v[0]&&p[k].high[4]===v[1])),ports);
const decl=(s,n)=>{const i=s.indexOf("private theorem "+n),r=s.slice(i),m=/\n(?:\/--|(?:private theorem|theorem|#print|end)\b)/.exec(r.slice(1));return(m?r.slice(0,m.index+1):r).trim();};
for(const n of ["ng_cell","g_cell"])check("exact prior private helper body "+n,decl(files.source,n)===decl(files.generic_parent,n));
check("index3 grows only within U>=4",files.source.includes("(hU : 4 ≤ U)")&&files.source.includes("g_cell u U 3 hu huG (by decide) (by omega)"));
check("ordinary fixed-index normalizations expose each delayed coefficient",["(u 0+carry u (U-1))%10","(u 1+carry u (U-2))%10","(u 2+carry u (U-3))%10","(q 2+carry q ((U+1)-3))%10"].every(s=>files.source.includes(s)));
return{schema:"p196-third-growth-author-checks-v1",status:"SOURCE_AND_BOUNDED_SCALAR_PASS_NOT_LEAN_ACCEPTANCE",checks_count:checks.length,checks,full_headers:[gp.endpoints[0].declaration,ap.endpoints[0].declaration],profile_fields:fields,actions:{native:0,accepted_proof_replay:0,census:0,provider_log:0,payload:0,ref:0}};
}