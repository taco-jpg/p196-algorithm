// Static composition review; no Lean/provider/native execution.
// Input keys: map,parts,source,audit,import_records,import_paths,raw296,raw598,foundation.

function utf8(s) {
 const out=[];
 for (const ch of s) {
  const c=ch.codePointAt(0);
  if(c<128)out.push(c);
  else if(c<2048)out.push(192|(c>>6),128|(c&63));
  else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));
  else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));
 }
 return out;
}
function padded(bytes) { const n=bytes.length, a=new Uint8Array(Math.ceil((n+9)/64)*64); a.set(bytes); a[n]=128; const bits=n*8,hi=Math.floor(bits/4294967296),lo=bits>>>0; let o=a.length-8; for(const x of [hi,lo])for(let sh=24;sh>=0;sh-=8)a[o++]=(x>>>sh)&255; return a; }
function sha256bytes(bytes) {
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(bytes),w=new Int32Array(64);
 const rr=(v,n)=>(v>>>n)|(v<<(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}
  let [A,B,C,D,E,F,G,H]=h;
  for(let i=0;i<64;i++){const t1=(H+(rr(E,6)^rr(E,11)^rr(E,25))+((E&F)^(~E&G))+K[i]+w[i])|0,t2=((rr(A,2)^rr(A,13)^rr(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}
  [A,B,C,D,E,F,G,H].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function sha1bytes(bytes){
 const a=padded(bytes),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Int32Array(80);
 const rl=(v,n)=>(v<<n)|(v>>>(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<80;i++)w[i]=rl(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let[A,B,C,D,E]=h;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rl(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rl(B,30);B=A;A=t;}
  [A,B,C,D,E].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function fingerprint(s){const b=utf8(s);return{bytes:b.length,sha256:sha256bytes(b),git_blob_sha1:sha1bytes(utf8("blob "+b.length+"\0").concat(b)),mode:"100644"};}

function hashEntries(entries,H){const sorted=entries.slice().sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});let b=[];for(const e of sorted){const mode=e.type==="tree"?"40000":e.mode;b.push(...H.utf8(mode+" "+e.path+"\0"));for(let i=0;i<40;i+=2)b.push(parseInt(e.sha.slice(i,i+2),16));}return H.sha1bytes(H.utf8("tree "+b.length+"\0").concat(b));}
function buildGitTree(rows,H){const root={children:{}};for(const row of rows){const parts=row.path.split("/");let n=root;for(let i=0;i<parts.length-1;i++){const k=parts[i];if(n.children[k]?.type==="blob")throw Error("path collision");n.children[k]??={children:{}};n=n.children[k];}const leaf=parts.at(-1);if(n.children[leaf])throw Error("duplicate path "+row.path);n.children[leaf]={type:"blob",sha:row.git_blob_sha1,mode:row.mode,bytes:row.bytes};}const trees=[];function walk(n,path){const entries=[];for(const[name,child]of Object.entries(n.children)){if(child.type==="blob")entries.push({path:name,type:"blob",sha:child.sha,mode:child.mode,size:child.bytes});else entries.push({path:name,type:"tree",sha:walk(child,path?path+"/"+name:name),mode:"040000"});}const sha=hashEntries(entries,H);trees.push({path,sha,entries});return sha;}return{sha:walk(root,""),trees,blob_count:rows.length,tree_count:trees.length};}

function canon(v){if(Array.isArray(v))return '['+v.map(canon).join(',')+']';if(v&&typeof v==='object')return '{'+Object.keys(v).sort().map(k=>JSON.stringify(k)+':'+canon(v[k])).join(',')+'}';return JSON.stringify(v);}

function strip(s){let o="",i=0,d=0;while(i<s.length){if(s.slice(i,i+2)==="/-"){d++;i+=2;continue;}if(d&&s.slice(i,i+2)==="-/"){d--;i+=2;continue;}if(d){o+=s[i]==="\n"?"\n":" ";i++;continue;}if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){o+=" ";i++;}continue;}o+=s[i++];}if(d)throw Error("comment");return o;}
function namespaceInventory(raw,strip){
 const stack=[],names=[];for(const line of strip(raw).split("\n")){let m;if(m=/^namespace ([A-Za-z0-9_.]+)/.exec(line)){stack.push(m[1]);continue;}if(m=/^end(?: ([A-Za-z0-9_.]+))?\s*$/.exec(line)){if(!stack.length||(m[1]&&m[1]!==stack.at(-1)))throw Error("end "+line);stack.pop();continue;}if(m=/^(private )?(theorem|def) ([A-Za-z0-9_]+)/.exec(line))names.push({name:stack.join(".")+"."+m[3],kind:m[2],private:!!m[1]});}return{names,balanced:stack.length===0};
}
function compositionBytes(M,parts,S,A,H){
 const rows=[],add=(id,p,e)=>rows.push({id,pass:!!p,evidence:e});
 const expected={source:"import Actual196FiveNineEightTwoStepPredecessorCore\n",audit:"import Actual196FiveNineEightEarlierHeadRefinementCore\n"},commands={source:[],audit:[]};
 for(const c of M.components)for(const kind of ["source","audit"]){
  const x=c[kind],raw=parts[c.key][kind],body=raw.slice(x.removed_exact_import_prefix.length),target=kind==="source"?S:A,at=target.indexOf(x.marker);
  add(c.key+"_"+kind+"_original",H.fingerprint(raw).git_blob_sha1===x.original.git_blob_sha1,x.original);
  add(c.key+"_"+kind+"_prefix",raw.startsWith(x.removed_exact_import_prefix),x.removed_exact_import_prefix);
  add(c.key+"_"+kind+"_body",JSON.stringify(H.fingerprint(body))===JSON.stringify(x.retained_body),x.retained_body);
  add(c.key+"_"+kind+"_contiguous",at>=0&&target.indexOf(x.marker,at+1)<0&&target.slice(at+x.marker.length,at+x.marker.length+body.length)===body,{start:at+x.marker.length});
  add(c.key+"_"+kind+"_inverse",x.removed_exact_import_prefix+body===raw,{exact:true});
  expected[kind]+=x.marker+body+"\n";commands[kind].push(...raw.match(/^#(?:check|print axioms) .+$/gm));
 }
 for(const kind of ["source","audit"]){const actual=kind==="source"?S:A;add("whole_"+kind,expected[kind]===actual,H.fingerprint(actual));add(kind+"_ordered56",commands[kind].length===56&&JSON.stringify(commands[kind])===JSON.stringify(M[kind+"_queries"])&&JSON.stringify(commands[kind])===JSON.stringify(actual.match(/^#(?:check|print axioms) .+$/gm)),{outputs:56});}
 return{rows,comparisons:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass)};
}
function compositionCurrent(M,S,A,inv,records,paths,raw296,raw598,F,parts,strip){
 const rows=[],add=(id,pass,evidence)=>rows.push({id,pass:!!pass,evidence});
 const imports=x=>[...x.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
 const by=Object.fromEntries(records.map(x=>[x.module,x]));
 const src=strip(S),aud=strip(A),final=parts.unique598_attachment.source;
 const pubs=inv.source.names.filter(x=>!x.private),lits=inv.audit.names.filter(x=>!x.private);
 add("source_sole_import",JSON.stringify(imports(src))===JSON.stringify(["Actual196FiveNineEightTwoStepPredecessorCore"]),imports(src));
 add("audit_sole_import",JSON.stringify(imports(aud))===JSON.stringify(["Actual196FiveNineEightEarlierHeadRefinementCore"]),imports(aud));
 add("same_required_module",M.module==="Actual196FiveNineEightEarlierHeadRefinementCore",M.module);
 for(const kind of ["source","audit"]){
  const list=inv[kind].names.filter(x=>!x.private);
  add(kind+"_balanced_namespaces",inv[kind].balanced,{balanced:inv[kind].balanced});
  add(kind+"_unique_public_names",new Set(list.map(x=>x.name)).size===list.length,{declarations:list.length});
  const thms=list.filter(x=>x.kind==="theorem").map(x=>x.name);
  add(kind+"_28_public_theorems",thms.length===28,{count:thms.length});
  const raw=kind==="source"?src:aud;
  const checks=[...raw.matchAll(/^#check\s+(\S+)\s*$/gm)].map(m=>m[1]);
  const axioms=[...raw.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  add(kind+"_queries_resolve_exact_endpoints",JSON.stringify(checks)===JSON.stringify(thms)&&JSON.stringify(axioms)===JSON.stringify(thms),{checks:checks.length,axiom_queries:axioms.length,fully_qualified:checks.every(x=>x.startsWith("P196."))});
 }
 add("three_retained_public_generic_defs",JSON.stringify(pubs.filter(x=>x.kind==="def").map(x=>x.name))===JSON.stringify(["prefixFrontier","growthCost","GrowthScheduleValid"].map(x=>"P196.Direct196Nongrowth.ScheduledActualPrefixes."+x)),pubs.filter(x=>x.kind==="def").map(x=>x.name));
 add("audit_has_only_28_literal_theorems",lits.length===28&&lits.every(x=>x.kind==="theorem"&&x.name.endsWith("_literal")),{count:lits.length});
 for(const [key,path] of Object.entries(paths))add("transitive_import_"+key,path.slice(0,-1).every((name,i)=>by[name]?.imports.includes(path[i+1])),path);
 add("raw296_imports_match_accepted_record",JSON.stringify(imports(raw296))===JSON.stringify(by.Actual196FiveNineEightTwoStepPredecessorCore.imports),imports(raw296));
 add("raw598_imports_match_accepted_record",JSON.stringify(imports(raw598))===JSON.stringify(by["P196.Direct196Nongrowth.Earlier000FiveNineEightFlatPredecessor"].imports),imports(raw598));
 const aliases=[...src.matchAll(/Lean\.mkPrivateNameCore\s+`(\S+)\s+`([A-Za-z0-9_.]+)/g)].map(m=>({module:m[1],name:m[2],offset:m.index}));
 add("three_same_module_private_aliases",aliases.length===3&&aliases.every(x=>x.module===M.module),aliases.map(({module,name})=>({module,name})));
 add("private_alias_targets_in_earlier_component",aliases.every(x=>inv.source.names.some(n=>n.private&&n.name===x.name)&&src.indexOf("private theorem "+x.name.split(".").at(-1))<x.offset),aliases.map(x=>x.name));
 add("parent_typed_if_guard",parts.consolidated598_r1.source.includes("have guard : 0<nextColumns q K 0 ∧ nextColumns q K 0≤10 :=\n    ⟨positive,outputBound⟩\n  simpa only [overflowPred,if_pos guard,first] using member"),"Explicit conjunction gives if_pos its expected proposition.");
 add("foundation_canonical_definition",F.includes("def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n"),"hd.2.1 supplies bounded digits; hd.2.2.2 supplies exact value.");
 add("foundation_value_injective_api",F.includes("theorem value_injective (a b : Nat → Nat) (L : Nat)\n    (ha : ∀ i, i < L → a i ≤ 9) (hb : ∀ i, i < L → b i ≤ 9)\n    (heq : value a L = value b L) : ∀ i, i < L → a i = b i"),"Digit equality is bounded to the same canonical width.");
 add("final_canonical_join_bounded_reflection",final.includes("have heq := value_injective d e L hd.2.1 he.2.1\n    (hd.2.2.2.trans he.2.2.2.symm)")&&final.includes("simp only [columnSum, reflected, heq i hi, heq (L - 1 - i) hm]"),"Both reflected indices are proved inside L.");
 add("final_original10_telescope",final.includes("(t L a z : Nat) (d : Nat → Nat)\n    (hL : 7≤L) (ha : a≤1) (hz : z≤1)\n    (hd : Canonical (orbit 196 t) d L)\n    (hp : wordPrefix (columnSum d L) 6=[5,9,8,9+5*a,14-a,10*a+5*z])"),{inputs:10});
 add("final_same_actual_times_and_widths",final.includes("same_canonical_columns (orbit 196 (t-2)) f fR (L-1) canF canFR 3 thirdRoom")&&final.includes("same_canonical_columns (orbit 196 (t-2)) f fH (L-1) canF canFH 3 thirdRoom"),"Both auxiliary witnesses are aligned with the original f at t-2, L-1.");
 add("final_room_derived_from_retained_parent",final.includes("have sourceRoom : 6≤L-1 := six_after_eleven L room")&&final.includes("Nat.lt_of_lt_of_le (by decide : 3<6) sourceRoom"),"No new width premise.");
 add("final_six_prefix_returns_to_original_f",final.includes("same_canonical_prefix (orbit 196 (t-2)) f fH (L-1) 6 canF canFH sourceRoom")&&final.includes("sameSix.trans prefixH"),"The selected f receives the unique six-prefix.");
 add("final_retains_selected_ef_and_all_parent_fields",final.includes("exact ⟨timeBound,bitSum,e,f,canE,flatE,mapE,relation,\n    canF,growF,mapF,options,headF,refined,exactHeads,oneBranch,\n    room,notTwo,aZero,zOne,uniqueF⟩"),"The final constructor returns the initially selected e and f with all parent fields.");
 add("no_new_unchecked_or_execution_commands",!/\b(?:sorry|admit|native_decide|unsafe)\b|^axiom\s|^#(?:eval|reduce)\b/m.test(src+"\n"+aud),"No sorry/admit/axiom/native_decide/unsafe/#eval/#reduce command.");
 return {rows,comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass)};
}
function reviewComposite(input){
 const inv={source:namespaceInventory(input.source,strip),audit:namespaceInventory(input.audit,strip)};
 const bytes=compositionBytes(input.map,input.parts,input.source,input.audit,{fingerprint});
 const current=compositionCurrent(input.map,input.source,input.audit,inv,input.import_records,input.import_paths,input.raw296,input.raw598,input.foundation,input.parts,strip);
 return {bytes,current};
}
// Actual review retained 62 passing byte checks, corrected two separator-newline
// observer predicates only, then ran 29 current interface checks. History is in evidence.
