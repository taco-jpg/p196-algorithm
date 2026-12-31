const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const F=Function("function fields(s){\n const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if(\"([{\".includes(str[i]))depth++;else if(\")]}\".includes(str[i]))depth--;else if(str[i]===\",\"&&depth===0)return i;}return -1;};\n function split(x){x=x.trim();if(x.startsWith(\"∀\"))return[{kind:\"fact\",text:x}];if(x.startsWith(\"∃\")){const c=comma(x);if(c<0)throw Error(\"existential boundary\");return x.slice(1,c).trim().split(/\\s+/).map(name=>({kind:\"witness\",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if(\"([{\".includes(x[i]))d++;else if(\")]}\".includes(x[i]))d--;else if(x[i]===\"∧\"&&d===0)return [{kind:\"fact\",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:\"fact\",text:x}];}return split(z);\n};return fields;")();



function checkHighEighteen(I, pins) {
  const apiP=Function(I.HELPER)().P;
  const rows=[];
  const check=(name,condition)=>rows.push({name,passed:!!condition});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=s=>s.replace(/\s/g,"");
  for(const [role,id] of Object.entries(pins)){
    const actual=H.ident(I[role]);
    check("identity:"+role+":bytes",actual.bytes===id.bytes);
    check("identity:"+role+":sha256",actual.sha256===id.sha256);
    check("identity:"+role+":git_blob",actual.git_blob===id.git_blob);
  }
  const S=I.SOURCE,meta=JSON.parse(I.API),inv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY);
  const own=[...apiP.scanLean(S).matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)/gm)]
    .map(m=>({...apiP.apiDecl(S,m[1],pins.SOURCE.git_blob),private:m[0].startsWith("private ")}));
  const pub=own.filter(d=>!d.private),map=new Map(own.map(d=>[d.name,d]));
  check("own declarations21",own.length===21);
  check("private14",own.filter(d=>d.private).length===14);
  check("public7",pub.length===7);
  check("public arguments91",pub.reduce((n,d)=>n+d.arity,0)===91);
  for(const d of own){
    const m=meta.declarations.find(x=>x.name===d.name);
    check("own:"+d.name+":present",!!m);
    for(const key of ["header","binders","type","body","declaration","qualified"])
      check("own:"+d.name+":"+key,m&&m[key]===d[key]);
    check("own:"+d.name+":args",m&&same(m.args,d.args));
    check("own:"+d.name+":arity",m&&m.arity===d.arity);
    check("own:"+d.name+":owner",m&&m.owner===pins.SOURCE.git_blob);
  }
  const parserPrefix=I.PARSER_CARRIER.slice(0,I.PARSER_CARRIER.indexOf("\nfunction "));
  check("reused audit-parser prefix",parserPrefix.length===7452&&I.PARSER_CARRIER.slice(7452,7453)==="\n");
  const generated=Function(I.GENERATOR)()(S,I.PARENT_FULL,I.DONOR_FULL,I.HELPER,parserPrefix);
  check("generated public byte-exact",generated.public===I.PUBLIC);
  check("generated full byte-exact",generated.full===I.FULL);
  check("API counts exact",same(meta.counts.public,generated.counts.public)&&same(meta.counts.full,generated.counts.full));
  const pa=A(I.PUBLIC,P),fa=A(I.FULL,P),old=A(I.PARENT_FULL,P),donor=A(I.DONOR_FULL,P);
  const fm=new Map(fa.map(x=>[x.query,x]));
  check("full declarations387",fa.length===387);
  check("full arguments3613",fa.reduce((n,d)=>n+d.args.length,0)===3613);
  check("full bodies212",fa.filter(d=>/exact (?:Iff\.rfl|rfl)\s*$/.test(d.proof)).length===212);
  check("public bodies4",pa.filter(d=>/exact (?:Iff\.rfl|rfl)\s*$/.test(d.proof)).length===4);
  check("no duplicate full query",fm.size===fa.length);
  check("parent366 literal assertions",old.length===366);
  for(const a of old){
    const b=fm.get(a.query);
    check("parent assertion literal:"+a.query,!!b&&a.block===b.block);
  }
  let shared=0,added=0;
  const om=new Map(old.map(x=>[x.query,x]));
  for(const a of donor){
    const b=fm.get(a.query);
    if(om.has(a.query)){
      shared++;
      check("shared donor type:"+a.query,!!b&&norm(a.type)===norm(b.type)&&norm(a.binders)===norm(b.binders));
    }else{
      added++;
      check("added donor assertion literal:"+a.query,!!b&&a.block===b.block);
    }
  }
  check("donor301 shared14 added",shared===301&&added===14);
  for(const d of pub){
    const expected=A(apiP.publicExample(d)+"\n\n#print axioms "+d.qualified+"\n",P)[0];
    for(const [label,list]of [["public",pa],["full",fa]]){
      const got=list.find(x=>x.query===d.qualified);
      check(label+":"+d.name+":full binders",!!got&&norm(got.binders)===norm(expected.binders));
      check(label+":"+d.name+":full type/body",!!got&&norm(got.type)===norm(expected.type));
      check(label+":"+d.name+":proof",!!got&&norm(got.proof)===norm(expected.proof));
      check(label+":"+d.name+":own namespace",!!got&&got.opens.includes(d.namespace));
    }
  }
  check("source query inventory",same([...S.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),pub.map(d=>d.qualified)));
  for(const d of meta.used_contracts){
    const body=I["OWNER_"+d.owner],actual=apiP.apiDecl(body,d.name,d.owner);
    check("owner:"+d.qualified+":full declaration",actual.declaration===d.declaration);
    check("owner:"+d.qualified+":header",actual.header===d.header);
    check("owner:"+d.qualified+":args",same(actual.args,d.args));
    check("owner:"+d.qualified+":body",actual.body===d.body);
    const expected=A(apiP.publicExample(actual)+"\n\n#print axioms "+actual.qualified+"\n",P)[0], got=fm.get(d.qualified);
    check("import audit:"+d.qualified,!!got&&norm(got.binders)===norm(expected.binders)&&norm(got.type)===norm(expected.type));
  }
  check("used contracts38",meta.used_contracts.length===38);
  const primitive=meta.primitive_carry,foundation=I["OWNER_"+primitive.source.git_blob];
  check("carry exact owner span",foundation.slice(primitive.offset_utf16,primitive.end_utf16)===primitive.body);
  check("carry canonical owner",primitive.declared_namespace==="DecimalDigits");
  check("carry recursive body identity",same(H.ident(primitive.body),primitive.identity));
  check("no obsolete carry owner assertion",!I.FULL.includes("FoldedDecimal.carry"));
  for(const d of meta.copied_private){
    const src=I["OWNER_"+d.source.git_blob],actual=apiP.apiDecl(src,d.name).declaration;
    check("copy:"+d.name+":literal",actual===map.get(d.name).declaration);
    check("copy:"+d.name+":record",actual===d.declaration);
    check("copy:"+d.name+":identity",same(H.ident(actual),d.identity));
  }
  check("literal copies10",meta.copied_private.length===10);
  let adapted=apiP.apiDecl(I.DONOR_SOURCE,"middle_eighteen_departure").declaration;
  const original=adapted;
  for(const [i,span]of meta.adapted_private.spans.entries()){
    check("adapter forward unique:"+i,adapted.split(span.before).length===2);
    adapted=adapted.replace(span.before,span.after);
  }
  check("adapter exact selected",adapted===map.get("high_middle_eighteen_departure").declaration);
  for(const [i,span]of [...meta.adapted_private.spans].reverse().entries()){
    check("adapter reverse unique:"+i,adapted.split(span.after).length===2);
    adapted=adapted.replace(span.after,span.before);
  }
  check("adapter exact reverse",adapted===original);
  check("adapter spans5",meta.adapted_private.spans.length===5);
  let rebuilt=inv.source.prefix;
  for(const piece of inv.source.pieces){
    let d;
    if(piece.mode==="new_literal_declaration")d=piece.declaration;
    else {
      d=apiP.apiDecl(I["OWNER_"+piece.owner],piece.donor_name).declaration;
      if(piece.mode==="exact_five_span_adapter")
        for(const span of piece.spans)d=d.replace(span.before,span.after);
    }
    check("inverse piece:"+piece.name,same(H.ident(d),piece.identity));
    rebuilt+=d+piece.gap_after;
  }
  check("whole exact source reconstruction",rebuilt===S);
  check("source immutable identity",same(inv.source.identity,pins.SOURCE));
  check("inverse old files untouched",inv.no_source_replacement===true&&inv.no_ref_action===true);
  const high=apiP.apiDecl(I.PARENT_SOURCE,"high_ten_to_existing_exit");
  const flat=apiP.apiDecl(I.PARENT_SOURCE,"direct_flat_high_to_existing_exit");
  for(const [newName,oldDecl]of [["high_ten_to_existing_exit_with_eighteen",high],["direct_flat_high_to_existing_exit_with_eighteen",flat]]){
    const d=map.get(newName);
    check("adapter:"+newName+":literal22",d.binders===oldDecl.binders&&d.arity===22);
    check("adapter:"+newName+":whole old type first",norm(d.type).startsWith("("+norm(oldDecl.type)+")∧"));
    check("adapter:"+newName+":single old call",(d.body.match(new RegExp("\\b"+oldDecl.name+"\\b","g"))||[]).length===1);
    check("adapter:"+newName+":retained first",d.body.includes("⟨retained,"));
  }
  const main=map.get("high_eighteen_departure_to_existing_exit"),restriction=map.get("HighEighteenDepartureRestriction"),local=map.get("HighEighteenDepartureExitData");
  check("supplied-record19",main.arity===19);
  check("supplied complete parent first",norm(main.type).startsWith("HighDirectFlatExitDataWPqhpguvij∧"));
  check("local whole EighteenDepartureExitData first",norm(local.body).startsWith("EighteenDepartureExitDataWPqhpgs∧"));
  check("restriction positive original count",restriction.body.includes("∀ count, 0 < count → i + 2 * count ≤ j →"));
  check("restriction SAME full walk",restriction.body.includes("HighDirectFlatWalk W P q h p g u v i j count"));
  check("restriction SAME j",restriction.body.includes("j = i + 2 * count + 1"));
  check("no new existential witness",!main.body.includes("Exists.choose")&&!restriction.body.includes("∃"));
  check("walk evaluated once",(main.body.match(/walk \(count - 1\)/g)||[]).length===1);
  check("middle index exact",main.body.includes("i + 2 * (count - 1) + 1 = s - 1"));
  check("current cells index exact",main.body.includes("i + 2 * (count - 1) + 2 = s"));
  check("current full cells reused",main.body.includes("savedCurrentCells"));
  check("positive s from count",main.body.includes("have spositive : 0 < s := by dsimp [s]; omega"));
  check("strict from actual exit",main.body.includes("have small : g j ≤ 4 := exited.1.1.1"));
  check("room before following donor",main.body.indexOf("have nextRoom : s + 1 < W")<main.body.indexOf("eighteen_departure_following"));
  check("room before following physical cells",main.body.indexOf("have nextRoom : s + 1 < W")<main.body.indexOf("physical_cells"));
  check("same before supplies exact exit",main.body.includes("before (s + 1) (by dsimp [s]; omega) earlier"));
  check("gZero is actual following",main.body.includes("have gZero : g (s + 1) = 0 := following.2.2.2.2.1"));
  check("preceding middle retained",main.body.includes("savedMiddle"));
  check("true current UV retained",map.get("HighEighteenUVAt").body.startsWith("TrueUVAt"));
  check("actual ordinary U/V1/1",map.get("HighEighteenUVAt").body.includes("carry u s = 1 ∧ carry v s = 1"));
  check("actual reflected/outgoing U join",map.get("HighEighteenUVAt").body.includes("carry u (W - s) = carry u (s + 1)"));
  check("actual reflected/outgoing V join",map.get("HighEighteenUVAt").body.includes("carry v (W - s) = carry v (s + 1)"));
  check("V8+10n",map.get("HighEighteenUVAt").body.includes("v s = 8 + 10 * carry v (s + 1)"));
  check("U3+10m+5n",map.get("HighEighteenUVAt").body.includes("u s = 3 + 10 * carry u (s + 1) + 5 * carry v (s + 1)"));
  check("both true inner1",map.get("HighEighteenUVAt").body.includes("carry u (W - (s + 1)) = 1 ∧ carry v (W - (s + 1)) = 1"));
  check("full following physical record",local.body.includes("H4CellsAt W P q h p g u v (s + 1)"));
  check("following V uses actual inherited inner",main.body.includes("rw [vInner] at followingV"));
  const vNext=map.get("HighEighteenFollowingVAt").body;
  for(const [label,part]of [
    ["Q0","q (s + 1) = 0"],["Q0value","v (s + 1) + carry v (s + 1) = 10"],
    ["Q0out","carry v (s + 2) = 1"],["Q0inner","carry v (W - (s + 2)) = carry v (s + 1)"],
    ["Q9","q (s + 1) = 9"],["Q9exception","v (s + 1) = 9 ∧ carry v (s + 1) = 0"],
    ["Q9exceptioncuts","carry v (s + 2) = 0 ∧ carry v (W - (s + 2)) = 1"],
    ["Q9regular","v (s + 1) = 14 ∧ carry v (s + 2) = 1"],
    ["Q9regularinner","carry v (W - (s + 2)) + carry v (s + 1) = 1"]
  ])check("following:"+label,vNext.includes(part));
  check("following zero uses true cell",map.get("following_v_zero").header.includes("Cell V 0 n 1 vo vi"));
  check("following nine uses true cell",map.get("following_v_nine").header.includes("Cell V 9 n 1 vo vi"));
  check("following nine keeps exact exceptional split",map.get("following_v_nine").body.includes("by_cases nine : V = 9"));
  check("Q18 current proof true inlet1/1",map.get("high_uv_eighteen_cells").header.includes("Cell U V 1 M ul ui")&&map.get("high_uv_eighteen_cells").header.includes("Cell V 18 1 N vl vi"));
  check("no old zero-ordinary cast",!main.body.includes("TenPhaseMiddleAt")&&!map.get("high_middle_eighteen_departure").header.includes("TenPhaseMiddleAt"));
  check("no new raw17 wrapper",!pub.some(d=>d.arity===17));
  check("no unsupported tactic or axiom",!/(\bby_contra\b|\bsorry\b|\badmit\b|native_decide|^axiom\s)/m.test(apiP.scanLean(S)));
  check("fixed strict source options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
  check("direct imports exact",same([...S.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[
    "P196.Direct196Nongrowth.TwoEntryDirectFlatHighTransport","P196.Direct196Nongrowth.TwoEntryTenEighteenDepartureExit"]));
  for(const [role,field]of [["PARENT_COMPLETE","members"],["DONOR_COMPLETE","records"],["PARENT_PEER_COMPLETE","records"],["DONOR_PEER_COMPLETE","members"]]){
    const obj=JSON.parse(I[role]);
    for(const m of obj[field])check("carrier:"+role+":"+m.path,same(H.ident(m.body),m.identity));
  }
  for(const role of ["PARENT_PEER_DECISION","DONOR_PEER_DECISION"]){
    const d=JSON.parse(I[role]);
    check("closed dependency source-only:"+role,JSON.stringify(d).includes("UNCOMPILED"));
    check("no inherited native admission:"+role,d.execution.native===0);
  }
  check("supply records same selected source",same(supply.selected_source,pins.SOURCE));
  check("supply original count not replaced",supply.index.new_count_selected===false);
  check("supply no old-phase cast",supply.scope.no_old_zero_ordinary_cast===true);
  const topics=JSON.parse(I.TOPICS).topics;
  check("40 source/math topics",topics.length===40&&topics.every(t=>t.status==="SOURCE_INSPECTED"&&t.native===false));

  const amendment=JSON.parse(I.AUDIT_AMENDMENT);
  check("amendment source unchanged",same(amendment.source_unchanged,pins.SOURCE));
  check("amendment public unchanged",same(amendment.public_unchanged,pins.PUBLIC));
  for(const change of amendment.changes){
    const oldBody=I["PRE_"+change.role],newBody=I[change.role];
    let f=oldBody;
    for(const span of change.spans){
      check("amendment forward bound:"+change.role,f.slice(span.offset_utf16,span.offset_utf16+span.before.length)===span.before);
      f=f.slice(0,span.offset_utf16)+span.after+f.slice(span.offset_utf16+span.before.length);
    }
    check("amendment exact forward:"+change.role,f===newBody);
    let b=newBody;
    for(const span of [...change.spans].reverse()){
      check("amendment reverse bound:"+change.role,b.slice(span.offset_utf16,span.offset_utf16+span.after.length)===span.after);
      b=b.slice(0,span.offset_utf16)+span.before+b.slice(span.offset_utf16+span.after.length);
    }
    check("amendment exact reverse:"+change.role,b===oldBody);
  }
  const marker="/- Exact missing Q9/Q18 donor contracts. -/";
  const prelude=I.FULL.slice(I.FULL.indexOf(marker)+marker.length,I.FULL.indexOf("example ",I.FULL.indexOf(marker)));
  const commands=prelude.split("\n").map(s=>s.trim()).filter(Boolean);
  const expectedCommands=[...new Set([...I.DONOR_FULL.slice(0,donor[301].offset).matchAll(/^open .+$/gm)].map(m=>m[0]))];
  check("donor prelude uses exact original complete commands",same(commands,expectedCommands));
  check("donor prelude commands valid",commands.length===95&&commands.every(s=>/^open (?:[A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*)(?:\s+\([A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*\))?$/.test(s)));
  for(const change of amendment.intermediate_changes){
    let back=I[change.role];
    for(const span of [...change.spans].reverse())back=back.slice(0,span.offset_utf16)+span.before+back.slice(span.offset_utf16+span.after.length);
    check("intermediate inverse identity:"+change.role,same(H.ident(back),change.before));
    for(const span of change.spans)back=back.slice(0,span.offset_utf16)+span.after+back.slice(span.offset_utf16+span.before.length);
    check("intermediate forward identity:"+change.role,back===I[change.role]);
  }
  const legacyManifest=JSON.parse(I.ORIGINAL_INPUT_MANIFEST);
  const legacy={...I};
  for(const role of ["GENERATOR","FULL","API","INVERSE"])legacy[role]=I["PRE_"+role];
  const legacyReport=Function(I.ORIGINAL_CHECKER)()(legacy,legacyManifest.inputs);
  check("original1450 report reproduced",JSON.stringify(legacyReport,null,2)+"\n"===I.ORIGINAL_REPORT);
  check("original15 comparison failures preserved",legacyReport.checks===1450&&legacyReport.passed===1435&&legacyReport.failed===15);
  check("audit command correction not compiler event",amendment.compiler_event===false&&amendment.candidate_source_changes===0);

  const failed=rows.filter(r=>!r.passed);
  return {schema:"p196.390.high-eighteen.source-data-report.v1",status:failed.length?"FAIL_SOURCE_DATA_CHECK":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",
    selected_source:pins.SOURCE,checks:rows.length,passed:rows.length-failed.length,failed:failed.length,failures:failed,rows,
    counts:{public:[7,91,4],full:[387,3613,212],own:21,private:14,literal_copies:10,adapted:1,used_contracts:38,topics:40},
    qualification:"Exact source/data/interface comparisons and recorded mathematical inspection only; no Lean parser, elaboration or proof execution.",
    execution:{javascript_source_data:1,lean_parser:0,lean_elaboration:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
}
return checkHighEighteen;
