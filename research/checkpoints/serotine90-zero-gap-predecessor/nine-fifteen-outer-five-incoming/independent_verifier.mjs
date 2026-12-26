function verifyOuterFiveIncoming(input) {
  const sha1 = function sha1Binary(b){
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
  const git = s => { const b=unescape(encodeURIComponent(s)); return sha1("blob "+b.length+"\0"+b); };
  const parse = function parse(source){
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
  const mask = function maskLean(s){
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
  const checks=[];
  const check=(name,pass,detail)=>{checks.push({name,result:pass?"PASS":"FAIL",detail});if(!pass)throw Error(name);};
  const equal=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  const artifacts=input.artifacts;
  const identities=Object.entries(artifacts).map(([name,a])=>({name,expected:a.sha,actual:git(a.text),utf8_bytes:unescape(encodeURIComponent(a.text)).length}));
  check("All supplied source and record identities",identities.every(x=>x.expected===x.actual),identities);
  const text=k=>artifacts[k].text, obj=k=>JSON.parse(text(k));
  const g=text("generic"),a=text("actual"),parent=text("parent"),template=text("canonical_template");
  const gp=parse(g),ap=parse(a),pp=parse(parent),ga=obj("generic_api"),aa=obj("actual_api"),inv=obj("inverse");
  const ge=gp.endpoints[0],ae=ap.endpoints[0],pe=pp.endpoints[0];
  check("Generic sole full19 endpoint",gp.endpoints.length===1&&ge.explicit_argument_count===19,ge);
  check("Actual sole full12 endpoint",ap.endpoints.length===1&&ae.explicit_argument_count===12,ae);
  check("Generic Foundation-only import",equal(gp.imports,["P196.Foundations.LychrelDigitSums"]),gp.imports);
  check("Actual exact two-module import",equal(ap.imports,[pp.module,gp.module]),ap.imports);
  check("Generic full API identity and header",ga.source_blob===artifacts.generic.sha&&ga.module===gp.module&&equal(ga.endpoints[0].explicit_arguments,ge.arguments)&&ga.endpoints[0].full_source_header===ge.declaration,ga.endpoints[0]);
  check("Actual full API identity and header",aa.source_blob===artifacts.actual.sha&&aa.module===ap.module&&equal(aa.endpoints[0].explicit_arguments,ae.arguments)&&aa.endpoints[0].full_source_header===ae.declaration,aa.endpoints[0]);
  for(const [name,p,api] of [["generic",gp,ga],["actual",ap,aa]]){
    const au=text(name+"_audit"),ep=p.endpoints[0],i=au.indexOf("example\n"),e=au.indexOf(" := by",i),app=/\n  exact ([^\n]+)\n\s+([^\n]+)/.exec(au);
    check(name+" complete imported audit header",au.slice(i,e)===ep.declaration.replace("theorem "+ep.name,"example"),{utf8_bytes:unescape(encodeURIComponent(au.slice(i,e))).length});
    check(name+" fully applied audit argument order",app[1]===ep.qualified&&equal(app[2].trim().split(/\s+/),ep.arguments),{qualified:app[1],arguments:app[2].trim().split(/\s+/)});
    check(name+" exactly one source axiom audit",equal([...text(name).matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),[ep.name])&&equal([...au.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),[ep.qualified]),{source:ep.name,imported:ep.qualified});
  }
  const pd=ga.public_definitions[0],start=g.indexOf("def "+pd.name),end=g.indexOf("\n\n",start);
  check("Public three-case definition exact",g.slice(start,end)===pd.literal_source,pd);
  check("Literal parent full header retained",pe.declaration===inv.derivation.literal_parent_header,pe.declaration);
  const renamed=pe.declaration.replace(...inv.derivation.actual_header_operation.replace_endpoint_name);
  check("Actual header is exact rename and append",ae.declaration===renamed+inv.derivation.actual_header_operation.append_exact,{rename:inv.derivation.actual_header_operation.replace_endpoint_name,appended:inv.derivation.actual_header_operation.append_exact});
  const body=a.slice(a.indexOf(ae.declaration)+ae.declaration.length+6);
  const obtain=/obtain ⟨([\s\S]*?)⟩ :=\s*actual196_residual_nongrowing_b_clock_restriction/.exec(body)[1].split(",").map(s=>s.trim());
  const refine=/refine ⟨([\s\S]*?)⟩/.exec(body)[1].split(",").map(s=>s.trim());
  check("All49 original bindings retained in order",obtain.length===49&&refine.length===50&&equal(obtain,refine.slice(0,-1))&&refine[49]==="?_",{obtain,refine});
  check("Both original guards preserved",obtain.slice(-2).join(",")==="hGrow,hStay"&&refine.slice(-3,-1).join(",")==="hGrow,hStay",obtain.slice(-2));
  const parentCalls=[...body.matchAll(/\bactual196_residual_nongrowing_b_clock_restriction\b/g)];
  check("One full12 parent call",parentCalls.length===1&&body.includes("k d p L j hcan hrep hj hgeom hhead hNines hTail"),{calls:parentCalls.length,arguments:pe.arguments});
  const block=(s,n)=>{const i=s.indexOf("private theorem "+n),e=s.indexOf("\n\n",i);if(i<0||e<0)throw Error(n);return s.slice(i,e);};
  const helper=block(a,"canonical_pair_step");
  check("Canonical helper byte-exact to reviewed template",helper===block(template,"canonical_pair_step"),{git_blob:git(helper),utf8_bytes:unescape(encodeURIComponent(helper)).length,template:artifacts.canonical_template.sha});
  const final=/exact ⟨du, dt, ds, u, t, s, U, T, S,([\s\S]*?)⟩\s*\n\n#print/.exec(a)[1].split(",").map(s=>s.trim());
  const wanted=["hdu","hdt","hds","hrepU","hrepT","hrepS","hu","ht","hs","hU4","hT4","hS4","hwUT","hut","hwTS","hts","hwSR","hsr","hstepUT","hstepTS","hstepSR","hvu","hvt","hvs","hIncoming"];
  check("Nine new witnesses and25 facts in exact order",equal(final,wanted),{witnesses:["du","dt","ds","u","t","s","U","T","S"],facts:final});
  const triples=[
    {digits:"du",width:"U",row:"u",offset:7,target:"t",targetDigits:"dt",targetWidth:"T",targetOffset:6},
    {digits:"dt",width:"T",row:"t",offset:6,target:"s",targetDigits:"ds",targetWidth:"S",targetOffset:5},
    {digits:"ds",width:"S",row:"s",offset:5,target:"r",targetDigits:"dr",targetWidth:"R",targetOffset:4}];
  check("Exact three earlier orbit constructions",triples.every(x=>a.includes("numeric196_width_bounds (k-"+x.offset+")")&&a.includes("let "+x.row+" : Nat → Nat := columnSum "+x.digits+" "+x.width)),triples);
  check("All three canonical admissibility derivations",triples.every(x=>a.includes("NormalizationBridge.canonical_admissible (orbit 196 (k-"+x.offset+")) "+x.digits+" "+x.width+" h"+x.digits)),triples.map(x=>({row:x.row,time:"k-"+x.offset})));
  check("All three SAME canonical pair joins",triples.every(x=>a.includes("(orbit 196 (k-"+x.offset+")) (orbit 196 (k-"+x.targetOffset+")) "+x.digits+" "+x.targetDigits+" "+x.row+" "+x.target+" "+x.width+" "+x.targetWidth)),triples);
  check("Last join retains existing dr/r/R",a.includes("(orbit 196 (k-5)) (orbit 196 (k-4)) ds dr s r S R\n    hds hdr hrepS hrepR hstepSR"),"No replacement r or independently assumed predecessor.");
  check("Actual guard selects eighth old fact r0=5",a.includes("obtain ⟨_, _, _, _, _, _, _, hr0, _, _, _⟩ := hStay hbNG hpNine"),{guard:["carry b B = 0","p 1 = 9"],old_field:8,value:"r 0 = 5"});
  check("Generic call uses exact actual witnesses",a.includes("u t s r U T S R hu ht hs hr hwUT hut hwTS hts hwSR hsr hr0"),ge.arguments);
  check("No extra caller assumption",equal(ae.arguments,pe.arguments),ae.arguments);
  check("Generic includes positive width1",!ge.declaration.includes("2 ≤")&&!ge.declaration.includes("4 ≤")&&g.includes("Nat.succ_le_of_lt hq.1"),"Admissible supplies0<L; this yields1≤L for the low carry bound.");
  const inverseResults=inv.operations.map((o,i)=>{const s=i===0?g:a,sh=git(s),n=unescape(encodeURIComponent(s)).length;return{path:o.forward.path,forward:o.forward.operation==="create"&&o.forward.requires.exists===false&&o.forward.result.exists===true&&o.forward.result.text===s&&o.forward.result.git_blob===sh&&o.forward.result.utf8_bytes===n,inverse:o.inverse.operation==="delete"&&o.inverse.requires.exists===true&&o.inverse.result.exists===false&&o.inverse.requires.text===s&&o.inverse.requires.git_blob===sh&&o.inverse.requires.utf8_bytes===n,same_path:o.forward.path===o.inverse.path};});
  check("Both complete source creations and inverses",inverseResults.length===2&&inverseResults.every(x=>x.forward&&x.inverse&&x.same_path),inverseResults);
  const forbidden=/(?<![\w.\'])(?:sorry|admit|native_decide|run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)(?![\w\'])|^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?axiom\s|set_option\s+debug\.|@\[\s*extern/m;
  check("Ordinary declaration source scope",!forbidden.test(mask(g))&&!forbidden.test(mask(a)),{forbidden_tokens:"none in comment/string-masked source",source_status:"SOURCE_ONLY_NATIVE_PENDING"});
  check("Pinned Lean4.19 successor-bound API",text("lean_nat_basic").includes("theorem succ_le_of_lt {n m : Nat} (h : n < m) : succ n ≤ m := h"),{repository:"leanprover/lean4",ref:"v4.19.0",path:"src/Init/Data/Nat/Basic.lean",git_blob:artifacts.lean_nat_basic.sha,line:344,declaration:"theorem succ_le_of_lt {n m : Nat} (h : n < m) : succ n ≤ m := h"});
  const scalar={growing_relaxed:[],nongrowing:{one:[],two:[],five:[]},actual_targets:{one:[],two:[],five:[]},checks:0};
  for(let x=0;x<=19;x++)for(let high=0;high<=1;high++)for(let low=0;low<=1;low++)for(let y=0;y<=9;y++){
    scalar.checks++;
    if(Math.floor((x+high)/10)===1&&y+10*low===x+1){if(x!==y+9)throw Error("Growing scalar counterexample");scalar.growing_relaxed.push([x,high,low,y]);}
  }
  for(let x=1;x<=18;x++)for(let high=0;high<=1;high++){
    const top=Math.floor((x+high)/10),low=Math.floor(x/10);
    const y=top===0?2*x+high:x+1-10*low;
    for(const [name,target] of [["one",1],["two",2],["five",5]]){
      if(y===target){
        scalar.actual_targets[name].push([x,high,low,top,y]);
        if(top===0)scalar.nongrowing[name].push([x,high]);
      }
    }
  }
  check("Independent growing-small scalar implication",scalar.growing_relaxed.length>0,scalar.growing_relaxed);
  check("Independent nongrowth5/2/1 boundary",equal(scalar.nongrowing,{one:[],two:[[1,0]],five:[[2,1]]}),scalar.nongrowing);
  check("Independent concrete growth target heads",Object.entries(scalar.actual_targets).every(([name,cells])=>cells.filter(x=>x[3]===1).every(x=>x[0]==={one:10,two:11,five:14}[name])),scalar.actual_targets);
  const age=[7,6,5].map(d=>({offset:d,min_age:77,min_earlier_time:77-d,min_numerator:77-d+11,min_width:Math.ceil((77-d+11)/4)}));
  check("Three4-width guards require no added time premise",age.every(x=>x.min_width>=4),age);
  check("Predecessor time differences are exact from77",age.every(x=>(77-x.offset)+1===77-(x.offset-1)),age.map(x=>["k-"+x.offset,"k-"+(x.offset-1)]));
  return {schema:"p196-outer-five-incoming-independent-mechanical-v1",status:"SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,identities,scalar,age,execution:{lean:false,native:false,accepted_replay:false,finite_target_census:false,provider_log:false,payload:false,ref_mutation:false},qualification:"Source/API/inverse review and bounded new scalar checks only; no kernel acceptance."};
}
