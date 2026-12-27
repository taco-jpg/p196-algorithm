(function(){
const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};
const review=function reviewOddFivePacket(raw,sha256) {
 const checks=[];function check(id,ok,detail){if(!ok)throw Error(id);const r={id,pass:true};if(detail!==undefined)r.detail=detail;checks.push(r);}
  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }

 function typeOf(d){return d.header.replace(/^(?:private\s+)?(?:theorem|def)\s+[A-Za-z0-9_'.]+\s*/,"");}
 function balancedEnd(s,i){const pair={"(":")","[":"]","{":"}"},stack=[pair[s[i]]];for(let j=i+1;j<s.length;j++){if(pair[s[j]])stack.push(pair[s[j]]);else if(")]}".includes(s[j])){if(stack.pop()!==s[j])throw Error("unbalanced term");if(!stack.length)return j+1;}}throw Error("unterminated term");}
 function bind(type){let pos=0,names=[];while(true){while(/\s/.test(type[pos]||""))pos++;if(!"({[".includes(type[pos]||"\0"))break;const end=balancedEnd(type,pos),inside=type.slice(pos+1,end-1),i=inside.indexOf(":");if(i<0)throw Error("untyped binder");names.push(...inside.slice(0,i).trim().split(/\s+/));pos=end;}while(/\s/.test(type[pos]||""))pos++;if(type[pos]!==":")throw Error("missing result colon");return {names,premises:type.slice(0,pos+1),result:type.slice(pos+1)};}
 function readTerm(s,pos){while(/\s/.test(s[pos]||""))pos++;if(s[pos]==="("){const e=balancedEnd(s,pos);return[s.slice(pos,e),e];}const m=/^[A-Za-z_][A-Za-z_0-9.]*|^[0-9]+/.exec(s.slice(pos));if(!m)throw Error("unsupported term "+s.slice(pos,pos+50));return[m[0],pos+m[0].length];}
 function callArgs(s,name,n){const at=s.indexOf(name);if(at<0)throw Error("missing call "+name);let pos=at+name.length,out=[];for(let k=0;k<n;k++){const v=readTerm(s,pos);out.push(v[0]);pos=v[1];}return out;}
 function splitTop(s,sep){let dep=0,start=0,a=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))dep++;else if(")]}".includes(s[i]))dep--;if(dep===0&&s.slice(i,i+sep.length)===sep){a.push(s.slice(start,i).trim());start=i+sep.length;i+=sep.length-1;}}a.push(s.slice(start).trim());return a;}
 function stripLets(s){while(/^\s*let\b/.test(s)){const e=s.indexOf("\n");if(e<0)throw Error("inline leading let unsupported");s=s.slice(e+1);}return s.trim();}
 function unparen(s){s=s.trim();while(s[0]==="("&&balancedEnd(s,0)===s.length)s=s.slice(1,-1).trim();return s;}
 function expanded(text,defs){const order=[],pat=new RegExp("\\b(?:"+Object.keys(defs).sort((a,b)=>b.length-a.length).join("|")+")\\b");let count=0;for(;;){const m=pat.exec(text);if(!m)break;if(++count>5000)throw Error("expansion budget");const name=m[0],d=defs[name],sub={};let pos=m.index+name.length;for(const param of d.parameters){const t=readTerm(text,pos);sub[param]="("+t[0]+")";pos=t[1];}const body=d.body.replace(/\b[A-Za-z_][A-Za-z_0-9]*\b/g,t=>sub[t]||t);text=text.slice(0,m.index)+"("+body+")"+text.slice(pos);if(!order.includes(name))order.push(name);}return {text,order,expansions:count};}
 const pp=pin(raw);check("exact packet SHA256",pp.bytes===2029687&&pp.sha256==="a6ef75f9a6763a1b82778cbfe2b52a284a96a641cb6d3c753c9fed41ef6514e4");check("genuine packet Git identity",pp.git_blob==="a3ac030493b699ad42055c1125eaf84ec4189fc8");
 const p=JSON.parse(raw),f=p.files,read=n=>{if(!f[n]||typeof f[n].content!=="string")throw Error("missing member "+n);return f[n].content;};
 check("exact 38 complete members",Object.keys(f).length===38&&p.file_count===38);
 const inventory={};for(const[n,v]of Object.entries(f)){const q=pin(v.content);for(const k of["bytes","sha256","git_blob"])check("member "+n+" "+k,q[k]===v[k]);inventory[n]=q;}
 const c=JSON.parse(read("CONSTRUCTION.json")),meta=JSON.parse(read("ENDPOINTS.json")),copies=JSON.parse(read("COPIED_HELPERS.json")),api=JSON.parse(read("API_MAP.json")),prov=JSON.parse(read("PROVENANCE.json"));
 const source=read("OneLowTwoBackOddFiveReturn.lean.txt"),audit=read("ImportedAudit.lean.txt"),d=declarations(source),parent=declarations(read("context/Parent.lean.txt")),first=declarations(read("context/FirstDeparture.lean.txt")),parentReview=JSON.parse(read("context/ParentReview.json")),parentConstruction=JSON.parse(read("context/ParentConstruction.json")),binding=JSON.parse(read("context/OneTenR1ApiBinding.json"));
 const module="P196.Direct196Nongrowth.OneLowTwoBackOddFiveReturn";
 check("module identity",p.module===module&&c.module===module&&meta.module===module);
 check("exact source",pin(source).git_blob==="66ea37e094bbf31928bb788525858c07e554691e"&&pin(source).bytes===25445&&pin(source).sha256==="c7f1a933cf188ace304fd1ef8e1172e56e00678fed46e94e380a6f657f659f76");
 check("exact audit",pin(audit).git_blob==="929421e29bea5972d640c5dfc13addd987b8b5c2"&&pin(audit).bytes===178350&&pin(audit).sha256==="04a9092d2cbd49797f75a1d3035251260c4f473f83d907444ad0fa2fde2ba7eb");
 for(const name of["source","audit"])for(const k of["bytes","sha256","git_blob"])check("metadata "+name+" "+k,pin(name==="source"?source:audit)[k]===p[name][k]&&p[name][k]===c[name][k]&&c[name][k]===meta[name][k]);
 check("source-only execution status",p.execution.new_native===0&&p.execution.old_native===0&&p.execution.provider_original_reads===0&&p.execution.ref_changes===0);
 check("only two literal imports",same(source.match(/^import .*$/gm),["import P196.Direct196Nongrowth.OneLowTwoBackOddTerminalDepartures","import P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture"]));
 for(const line of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])check("source option "+line,source.includes(line));
 check("no new holes or axiom declarations",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(source));
 check("source construction exact",source===c.header+c.parts.map(read).join("\n")+"\nend "+module+"\n");
 for(const part of c.parts)for(const key of["bytes","sha256","git_blob"])check("construction part "+part+" "+key,pin(read(part))[key]===c.part_pins[part][key]);
 check("parent full review identity",pin(read("context/ParentReview.json")).git_blob==="1b6e9b32ce963bf6a8dd8cecc92e62fb80ce2a3b"&&parentReview.status==="PASS_SOURCE_API_MATHEMATICS"&&parentReview.check_count===533&&parentReview.finding_count===23);
 check("parent source bound to independent review",same(pin(read("context/Parent.lean.txt")),parentReview.source));
 check("current R1 binding retained",pin(read("context/OneTenR1ApiBinding.json")).git_blob==="61a6ba705bb277d0f9538d77dcc8b235ff144854"&&binding.descendant_source.git_blob===pin(read("context/Parent.lean.txt")).git_blob&&binding.current_dependency.source.git_blob===pin(read("context/OneTenR1.lean.txt")).git_blob&&binding.descendant_source_changes===0&&binding.descendant_audit_changes===0);
 for(const[n,q]of Object.entries(prov.context_source_pins))for(const k of["bytes","sha256","git_blob"])check("context provenance "+n+" "+k,pin(read("context/"+n))[k]===q[k]);
 check("15 exact helper names",Object.keys(copies.bodies).length===15&&same(Object.keys(copies.bodies),Object.keys(copies.origins)));
 const copyCounts={};for(const[name,body]of Object.entries(copies.bodies)){const o=copies.origins[name],origin=declarations(read(o.path))[name];check("literal private helper "+name,d[name].private&&origin.private&&d[name].text===body&&body===origin.text);for(const k of["bytes","sha256","git_blob"]){check("helper declaration pin "+name+" "+k,pin(body)[k]===o.declaration[k]);check("helper owner pin "+name+" "+k,pin(read(o.path))[k]===o.source[k]);}copyCounts[o.path]=(copyCounts[o.path]||0)+1;}
 check("13 parent plus one current R1 plus one scalar helper",same(copyCounts,{"context/Parent.lean.txt":13,"context/OneTenR1.lean.txt":1,"context/SeventeenFollowing.lean.txt":1}));
 check("complete copied block exact",read("CopiedHelpers.lean.inc")===Object.values(copies.bodies).join("\n"));
 const privateNew=Object.keys(d).filter(n=>d[n].private&&!copies.bodies[n]);
 check("exact five new private proofs",same(privateNew,["five_ten_row","six_previous_upper","six_sixteen_mismatch","smaller_selected_distance","following_five_of_successor"]));

 const publicNames=Object.keys(d).filter(n=>d[n].kind==="theorem"&&!d[n].private);
 check("exact full3 endpoint order",same(publicNames,["actual_low_one_zero_zero_back_one_one_one","physical_odd_five_terminal_return","selected_odd_five_terminal_return"]));
 check("argument arities 15 18 29",same(publicNames.map(n=>bind(typeOf(d[n])).names.length),[15,18,29]));
 check("metadata endpoint count",meta.full_endpoint_count===3&&p.full_endpoint_count===3&&same(p.argument_counts,[15,18,29]));
 for(const e of meta.endpoints){check("public complete type "+e.name,typeOf(d[e.name])===e.source_type);check("public all arguments "+e.name,same(bind(e.source_type).names,e.argument_names)&&e.argument_names.length===e.argument_count);}
 const parentName="selected_odd_one_ten_terminal_departures",parentType=bind(typeOf(parent[parentName])),selectedType=typeOf(d.selected_odd_five_terminal_return),supplierType=bind(typeOf(first.first_non_nine_reduced));
 const addition="(u (i+1)=8 → i+2<selected →\n    let m := ((i+1)+1)+1\n    ∀ count, OddOneTenStop e u E L m selected count →\n      let p := (m+2*count)+1\n      p<selected → u p=5 → OddFiveTerminalProgress e u E L p selected)";
 check("all 29 original parent names and premises",same(parentType.names,c.parent_arguments)&&parentType.names.length===29&&parentType.premises===c.literal_parent_premises&&bind(selectedType).premises===parentType.premises);
 check("literal complete parent conclusion",parentType.result===c.literal_parent_conclusion);
 check("only explicit universal U5 consequence appended",selectedType===parentType.premises+"\n  ("+parentType.result.trim()+") ∧\n  "+addition&&c.literal_new_consequence===addition);
 check("selected proof emitted exactly",read("Selected.lean.inc").endsWith(" := by\n"+read("SelectedProof.lean.inc")+"\n"));
 check("same complete finite supplier conclusion",d.OddFiveReturnFrontier.body.trim()===supplierType.result.trim()&&c.literal_complete_frontier_conclusion===supplierType.result&&c.frontier_supplier_premises===supplierType.premises);
 check("all finite supplier 20 arguments",same(supplierType.names,c.frontier_supplier_arguments)&&supplierType.names.length===20);
 for(const[fq,entry]of Object.entries(api.public_calls)){const n=fq.split(".").pop(),s=declarations(read(entry.context))[n];check("actual public supplier "+fq,s&&!s.private&&typeOf(s)===entry.complete_type);check("actual public arity "+fq,same(bind(typeOf(s)).names,entry.argument_names)&&entry.argument_count===entry.argument_names.length);for(const k of["bytes","sha256","git_blob"])check("public supplier source pin "+fq+" "+k,pin(read(entry.context))[k]===entry.source[k]);}
 const defs={};for(const[n,v]of Object.entries(parentReview.definitions)){defs[n]=v;check("inherited reviewed definition "+n,same(v,parentConstruction.source_definitions[n]));}
 check("36 complete inherited definitions",Object.keys(defs).length===36&&Object.keys(parentConstruction.source_definitions).length===36);
 for(const[path,name]of[["context/NineCorridor.lean.txt","Frame"],["context/Boundary.lean.txt","BoundaryRows"]]){const dec=declarations(read(path))[name];defs[name]={parameters:bind(typeOf(dec)).names,body:dec.body.trim()};}
 for(const[name,v]of Object.entries(d))if(v.kind==="def"){check("new definition name unshadowed "+name,!defs[name]);defs[name]={parameters:bind(typeOf(v)).names,body:v.body.trim()};}
 check("42 source definitions complete",Object.keys(defs).length===42&&same(Object.keys(defs),Object.keys(c.source_definitions)));
 const alpha={},maps={},corpus=Object.values(defs).map(x=>x.body).join("\n");
 for(const[name,v]of Object.entries(defs)){
   check("literal source definition "+name,same(v,c.source_definitions[name]));
   const locals=[...v.body.matchAll(/\blet\s+([A-Za-z_][A-Za-z_0-9]*)/g)].map(m=>m[1]);
   for(const m of v.body.matchAll(/[∀∃]\s*([^,]+),/g)){const names=m[1].trim();check("simple quantified binder "+name+" "+names,/^[A-Za-z_][A-Za-z_0-9]*(?:\s+[A-Za-z_][A-Za-z_0-9]*)*$/.test(names));locals.push(...names.split(/\s+/));}
   const unique=[...new Set(locals)],mapping=Object.fromEntries(unique.map(n=>[n,"audit_"+name+"_"+n]));
   check("no formal/local shadowing "+name,unique.every(n=>!v.parameters.includes(n)));
   check("fresh audit names "+name,Object.values(mapping).every(n=>!new RegExp("\\b"+n+"\\b").test(corpus)));
   const body=v.body.replace(/\b[A-Za-z_][A-Za-z_0-9]*\b/g,n=>mapping[n]||n);
   alpha[name]={parameters:v.parameters,body};maps[name]=mapping;
   const inverse=Object.fromEntries(Object.entries(mapping).map(([a,b])=>[b,a]));
   check("exact alpha inverse "+name,body.replace(/\b[A-Za-z_][A-Za-z_0-9]*\b/g,n=>inverse[n]||n)===v.body);
   check("all local alpha names "+name,same(mapping,c.audit_local_binder_renamings[name]));
   check("exact alpha definition "+name,same(alpha[name],c.audit_definitions[name]));
 }
 const endpointTable=[],auditExamples=[];
 for(const e of meta.endpoints){
   const expandedType=expanded(typeOf(d[e.name]),alpha);
   check("independently expanded full type "+e.name,expandedType.text===e.expanded_type);
   check("exact ordered expansions "+e.name,same(expandedType.order,e.unfolded_definitions));
   const example="example "+expandedType.text+" := by\n  simpa only ["+expandedType.order.join(",")+"] using ("+module+"."+e.name+" "+e.argument_names.join(" ")+")\n";
   check("complete literal example "+e.name,example===e.complete_audit_example);
   auditExamples.push(example);endpointTable.push({name:e.name,fully_qualified_name:e.fully_qualified_name,argument_count:e.argument_count,argument_names:e.argument_names,complete_public_header:d[e.name].header,complete_literal_audit:example,unfolded_definitions:expandedType.order,expansion_count:expandedType.expansions});
 }
 const opens=source.match(/^open .*$/gm),auditBuilt="import "+module+"\n\n"+opens.map(s=>s+"\n").join("")+"open "+module+"\nset_option autoImplicit false\n\n"+auditExamples.join("\n")+"\n"+meta.endpoints.map(e=>"#print axioms "+e.fully_qualified_name+"\n").join("");
 check("complete full3 audit independently reproduced",auditBuilt===audit);
 check("all inherited source open scopes retained",read("context/Parent.lean.txt").match(/^open .*$/gm).every(line=>opens.includes(line)));
 check("both finite quantifier witnesses alpha-renamed",maps.OddFiveReturnFrontier.j==="audit_OddFiveReturnFrontier_j"&&maps.OddFiveReturnFrontier.b==="audit_OddFiveReturnFrontier_b"&&maps.OddFiveReturnFrontier.k==="audit_OddFiveReturnFrontier_k");
 const projection={};for(const name of["OddFiveTerminalFollowing","OddFiveTerminalPoint","OddFiveReturnPoint","OddFiveStrictReturn","Frame","OddTerminalSuccessor"]){projection[name]=splitTop(stripLets(defs[name].body),"∧").map(compact);}
 check("original following projection has 17 fields",projection.OddFiveTerminalFollowing.length===17);
 check("original point projection has four fields",projection.OddFiveTerminalPoint.length===4);
 check("new actual point projection has seven fields",projection.OddFiveReturnPoint.length===7);
 check("strict return projection has 33 fields",projection.OddFiveStrictReturn.length===33);
 check("returned frame has all eight fields",projection.Frame.length===8);
 check("whole following retained in strict and terminal profiles",projection.OddFiveStrictReturn[0]==="OddFiveTerminalFollowingeuELpselected"&&compact(defs.OddFiveTerminalProgress.body).includes("OddFiveTerminalFollowingeuELpselected∧"));
 check("four correlated U5 successor rows retained",splitTop(defs.OddFiveTerminalRows.body,"∨").length===4);

 const point=d.actual_low_one_zero_zero_back_one_one_one.body,physical=d.physical_odd_five_terminal_return.body,selected=d.selected_odd_five_terminal_return.body;
 const callChecks=[
  ["auxiliary scalar output",point,"bounded_low_one_zero_one_scalar",["(u k)","(T k)","(R k)","((R k+1)%10+(R k+phi)%10)","eta","theta","phi","hUpper","hEta","hTheta","hPhi","hUBack","hT","hTBack","hR","hRBack","rfl"]],
  ["public actual lower14",physical,"ElevenFiveFourMirroredZeroOneOneNoTen.actual_one_low_two_reflected_carries_lower_fourteen",["u","L","n","hu","hnL","hU0","hULN","hEtaOne","hThetaK"]],
  ["finite exact20",physical,"OneLowTwoBackFirstDeparture.first_non_nine_reduced",["e","u","E","L","n","selected","he","hu","hEL","heg","heu","hn0","hnLe","hSelectedRoom","hU0","hT0","hR0","hFrame","hBefore","hExitAt"]],
  ["matched base6 to8",physical,"matched_incoming",["e","u","E","L","k","6","8","he","hEL","heg","heu","hk0","hkE","hPrevious","hCurrentLow","hUK","(by decide)","(by decide)"]],
  ["actual scalar point15",physical,"actual_low_one_zero_zero_back_one_one_one",["u","L","k","hu","hkL","hU0","hT0","hR0","hULK","hUBK","hTLK","hTBK","hRLK","hRBK","hUpper"]],
  ["full parent29",selected,"selected_odd_one_ten_terminal_departures",parentType.names],
  ["selected physical18",selected,"physical_odd_five_terminal_return",["e","u","E","L","p","selected","he","hu","hEL","heg","heu","hU0","hT0","hR0","hFollowing","hSelectedRoom","hAtPrefix","hExit"]]
 ];
 const actualCalls={};for(const[label,body,name,expected]of callChecks){const actual=callArgs(body,name,expected.length);check("exact complete call "+label,same(actual,expected));actualCalls[label]={endpoint:name,arguments:actual};}
 for(const s of[
 "have hTWidth : nextWidth u L=L := by\n    unfold nextWidth\n    exact if_pos (show carry u L=0 from hU0)",
 "have hRWidth : nextWidth T L=L := by\n    unfold nextWidth\n    exact if_pos (show carry T L=0 from hTNG)",
 "have hTAdm : Admissible L T := by\n    simpa only [hTWidth] using NormalizationBridge.admissible_next u L hu",
 "have hRAdm : Admissible L R := by\n    simpa only [hRWidth] using NormalizationBridge.admissible_next T L hTAdm",
 "change Q k=(R k+carry R k)%10+(R k+phi)%10 at hQ",
 "rw [hRLAt,Nat.add_zero] at hQ",
 "obtain ⟨hRNine,_hAuxZero,hThetaOne,hPhiOne,hCases⟩ := hRows",
 "have hQNine : Q k=9 := calc\n    Q k=R k%10+(R k+phi)%10 := hQ\n    _=9 := by rw [hRNine,hPhiOne]"
 ])check("actual point equation "+s.split("\n")[0],point.includes(s));
 check("actual point does not assert auxiliary Q0",!point.includes("Q k=0")&&point.includes("_hAuxZero"));
 const noTen=declarations(read("context/NoTen.lean.txt")).actual_one_low_two_reflected_carries_lower_fourteen;
 check("NoTen needs no Q or T low input",same(bind(typeOf(noTen)).names,["u","L","i","hu","hi","hU0","hUL","hUB","hTB"])&&!typeOf(noTen).includes("Q"));
 const neededPhysical=[
 "have hkLe : k≤selected := Nat.succ_le_of_lt hJStrict",
 "have hkE : k<E := Nat.lt_of_le_of_lt hkLe hSelectedRoom",
 "have hKStrict : k<selected := nine_before_selected Q k selected hkLe hQKAt hExitAt",
 "have hnLe : n≤selected := Nat.succ_le_of_lt hKStrict",
 "have hnE : n<E := Nat.lt_of_le_of_lt hnLe hSelectedRoom",
 "have hPreviousAt : e j=6+9*carry e (E-j)",
 "have hCurrentLow : carry e k=carry e (E-(k-1))",
 "have hUpper := six_previous_upper (u k) (output e k)",
 "have hUKSixteen : u k=16 := hSixteen.1",
 "have hEtaOne : carry u (L-(k+1))=1 := hSixteen.2.2.1",
 "have hNextGrowth := growth_identity e E n he heg hn0 hnE",
 "rw [heu n hnL,hPrevNine,hPrevBack,Nat.mul_one] at hNextGrowth",
 "exact False.elim (fourteen_not_upper_nine (u n) hLarge hSmall)",
 "have hFrame : Frame e u E L n 8 :=\n      ⟨hFramePrevious,hFrameLow,hULN,hEtaK,hTLN,hThetaK,hRLN,hPhiK⟩",
 "have hRank := smaller_selected_distance p n selected hPN hnLe",
 "exact hPrefixAt q (Nat.le_trans (Nat.le_of_lt hPN) hNQ) hQSelected",
 "· exact Or.inl hSelected"
 ];
 for(const s of neededPhysical)check("physical transport "+s.split("\n")[0],physical.includes(s));
 check("entire old following returned before branch split",physical.includes("change OddFiveTerminalFollowing e u E L p selected ∧ _\n  refine ⟨hFollowing,?_⟩"));
 check("selected equality all three exits unchanged",physical.includes("(j=selected ∧ u j=11 ∧ (Q j=10 ∨ Q j=11 ∨ Q j=14)) := hPosition")&&compact(defs.OddFiveTerminalProgress.body).includes("(Q(p+1)=10∨Q(p+1)=11∨Q(p+1)=14)"));
 check("strict return has no invented strict n premise",typeOf(d.physical_odd_five_terminal_return).indexOf("n<selected")<0&&projection.OddFiveStrictReturn.includes("n≤selected")&&!projection.OddFiveStrictReturn.includes("n<selected"));
 const expectedStrict=[
 "OddFiveTerminalFollowing e u E L p selected","j<selected","u j=10","T j=1","R j=4","Q j=9","e j=6+9*carry e (E-j)","carry e k=carry e (E-j)","carry u k=1","carry T k=0","carry R k=0","carry u (L-k)=1","carry T (L-k)=1","carry R (L-k)=1","k≤selected","k<E","OddFiveReturnPoint u L k","u k=14","T k=9","R k=9","Q k=9","carry u (L-(k+1))=0","carry T (L-(k+1))=1","carry R (L-(k+1))=1","e k=8+9*carry e (E-k)","carry e n=carry e (E-k)","OddMatchedCases (e k) (carry e (E-k)) (carry e n) 8","k<selected","n≤selected","n<E","selected-n<selected-p","Frame e u E L n 8","OddFiveReturnFrontier e u E L n selected"
 ].map(compact);
 check("all 33 exact correlated return fields",same(projection.OddFiveStrictReturn,expectedStrict));
 check("selected whole-parent conjunction retained",selected.includes("refine ⟨hParent,?_⟩"));
 for(const s of[
 "intro count hStop hStrict hFive",
 "hParent.2 hEight hNextStrict count hStop hStrict",
 "have hStart : i≤p := stop_after_start i m count (original_start_before_m i)",
 "exact hPrefix q (Nat.le_trans hStart hPQ) hQSelected"
 ])check("same-count selected transport "+s,selected.includes(s));
 check("no replacement existential witness or new induction",!/\b(?:rcases|obtain)\s+.*\bselected\b/.test(selected)&&!/\b(?:induction|strongRecOn|choose)\b/.test(selected));
 check("literal finite frontier keeps both base8/base1 strict and equality",compact(defs.OddFiveReturnFrontier.body).includes("((j<selected∧b=8∧uj=8)∨(j<selected∧b=1∧uj=4)∨(j=selected∧uj=8))"));
 check("finite frontier includes all earlier complete boundary data",defs.OddFiveReturnFrontier.body.includes("u j≠9 ∧ (∀ k, start≤k → k<j → u k=9)")&&defs.OddFiveReturnFrontier.body.includes("BoundaryRows (u j) (T j) (R j) (Q j)"));
 check("helper upper16 needs no old-bit bound",typeOf(d.six_previous_upper).includes("value≤16")&&!typeOf(d.six_previous_upper).includes("alpha≤1"));
 check("helper mismatch actual column and reflection retained",typeOf(d.six_sixteen_mismatch).includes("digit+10*lowNext=a+alpha")&&typeOf(d.six_sixteen_mismatch).includes("back=(a+delta)/10")&&typeOf(d.six_sixteen_mismatch).includes("alpha=0 ∧ back=1 ∧ digit=9 ∧ a=9 ∧ lowNext=0 ∧ delta=1"));
 check("strict rank uses exact nonnegative distance guards",typeOf(d.smaller_selected_distance).includes("(hPN : p<n) (hN : n≤selected) : selected-n<selected-p"));
 check("actual digit bound API is nine",read("context/Foundation.lean.txt").includes("theorem output_bounded")&&/output_bounded[\s\S]{0,160}≤ 9/.test(read("context/Foundation.lean.txt")));
 const suppliedRows=[{u:14,t:9,r:9,q:9,eta:0,theta:1,phi:1,uNext:1,tNext:0,rNext:0},{u:16,t:14,r:9,q:9,eta:1,theta:1,phi:1,uNext:1,tNext:1,rNext:0}];
 for(const row of suppliedRows){const{x,t,r,q,eta,theta,phi}=Object.assign({x:row.u},row);check("supplied row actual three emissions U"+x,t===(x+1)%10+(x+eta)%10&&r===t%10+(t+theta)%10&&q===r%10+(r+phi)%10);check("supplied row actual three back cuts U"+x,Math.floor((x+eta)/10)===1&&Math.floor((t+theta)/10)===1&&Math.floor((r+phi)/10)===1);check("supplied row outgoing carries U"+x,Math.floor((x+1)/10)===row.uNext&&Math.floor(t/10)===row.tNext&&Math.floor(r/10)===row.rNext);check("auxiliary scalar Q differs U"+x,(r+1)%10+(r+phi)%10===0&&q===9);}

 const findings=[
 "The exact a3ac packet and all 38 complete member bodies are authenticated. This is an independent source/API/mathematics review, not native acceptance.",
 "All three public types are inspected with exact argument lists 15, 18 and 29. The selected endpoint retains all 29 parent premises and the entire prior conclusion byte-for-byte before its new consequence.",
 "The selected consequence universally strengthens every existing count and stop witness. It does not replace the original selected index, choose a new stop or add a room premise.",
 "Fifteen copied private helpers match their literal suppliers: thirteen from the whole reviewed parent, one from current OneTen R1 and one from SeventeenFollowing. The complete 533-check/23-finding parent review is reused only for its exact preserved bytes.",
 "The current OneTen R1 API binding is retained separately from the historical a3a5 source. This source review does not infer new acceptance from either provenance label.",
 "The five new private proofs are bounded row extraction, a growth upper bound, a six/sixteen mismatch, strict distance arithmetic and a branch projection. Their hypotheses match actual caller facts.",
 "At the actual low100/back111 point, the copied low101 scalar receives an auxiliary output expression as its fourth scalar. The source never equates that auxiliary zero with the actual Q column.",
 "The actual R-low-zero recurrence independently derives Q=9. Both U14 and U16 rows and all outgoing carries remain in the new point theorem.",
 "The original U5 following profile is returned whole. Its j=selected arm retains U11 with all Q10/Q11/Q14 exit alternatives.",
 "In the strict j=p+1 arm, the existing U10 row supplies T1/R4/Q9 and actual outgoing low100/reflected111 at k=j+1.",
 "The old E value is 6+9*back with the matching low carry. The actual growth identity and digit/back bounds derive U_k<=16 without an additional caller bound.",
 "The next room is derived from j<selected and selected<E. Q_k=9 excludes k=selected, hence n=k+1<=selected<E; n=selected remains allowed.",
 "For U16, the actual growth/column/reflection balances force oldBack0, E_k9 and E-back1. The next growing column gives U_n<=9.",
 "The existing public nine-argument NoTen lower14 theorem applies at that same n using only U-low1, U-back1 and T-back1. It needs no Q premise or T-low premise and contradicts the derived upper9.",
 "For U14, matched_incoming is applied with base6 and increment8. Both matched E8/E17 aliases and the exact next Frame are retained.",
 "The exact full twenty-argument first_non_nine_reduced supplier is called at n with the same selected exit and the restricted original Q-nine prefix. Its complete result, earlier U-nine history, actual BoundaryRows and strict/equality alternatives are copied literally.",
 "The distance selected-n<selected-p follows from p<n<=selected over Nat. The theorem supplies a smaller finite subproblem; it asserts no new global induction or universal termination.",
 "All 33 correlated strict-return fields and all eight Frame fields are checked against the exact returned tuple and actual indexed carry definitions.",
 "The full audit uses all 36 reviewed inherited predicates plus Frame, BoundaryRows and four new predicates. The checker independently reconstructs 42 definitions, renames every local let/quantifier binder, verifies exact inverses and reproduces all 178350 audit bytes.",
 "Multiple quantified witnesses, including both j and b in the finite frontier, are independently alpha-renamed. Every inherited open scope and all three fully qualified axiom-print targets are retained.",
 "The two supplied scalar rows are checked against their actual recurrence and carry equations. There is no scalar assignment search or model enumeration.",
 "No source correction was found. Actual Lean elaboration, kernel replay, full-audit execution and any performance or acceptance claim remain outside this source-only review."
 ];
 return {schema:"p196-independent-odd-five-finite-return-source-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY",reviewer:"verification_route",source_author:"support_witness_lean",packet:pp,module,source:pin(source),audit:pin(audit),full_endpoint_count:3,argument_counts:[15,18,29],check_count:checks.length,checks,finding_count:findings.length,findings,complete_member_inventory:inventory,full_endpoint_table:endpointTable,complete_current_source:source,definitions:defs,copied_helper_origins:copies.origins,actual_supplier_calls:actualCalls,exact_correlated_projection:projection,supplied_point_rows:suppliedRows,parent_review:pin(read("context/ParentReview.json")),current_dependency_binding:pin(read("context/OneTenR1ApiBinding.json")),source_correction_required:false,execution:{pure_cloud_javascript:true,python:false,host_probe:false,new_native:0,old_native:0,provider_original_reads:0,binary_reads:0,ref_changes:0,scalar_assignment_search:false,acceptance_credit:0},qualification:"The complete current source, whole selected parent, exact public supplier APIs and literal full3 audits are reviewed. Reused source authorities do not confer native acceptance on this new module."};
}
;
return function reviewOddFivePacketRaw(raw){return review(raw,sha256);};
})()
