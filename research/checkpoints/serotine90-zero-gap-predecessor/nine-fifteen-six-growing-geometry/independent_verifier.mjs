function reviewSixRowTransition(input) {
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
 const git=s=>{const b=unescape(encodeURIComponent(s));return sha1("blob "+b.length+"\0"+b);};
 const parse=function parse(source){
 const ns=[...source.matchAll(/^namespace\s+(\S+)/gm)].map(m=>m[1])[0];
 const out=[];
 for(const m of source.matchAll(/^theorem\s+([A-Za-z0-9_']+)/gm)){
  const p=source.indexOf(":= by",m.index);if(p<0)throw Error("No proof "+m[1]);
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
 const mask=function maskLean(s){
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
 const checks=[],check=(name,pass,evidence)=>{checks.push({name,result:pass?"PASS":"FAIL",evidence});if(!pass)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
 const text=n=>input[n].text,obj=n=>JSON.parse(text(n));
 const identities=Object.entries(input).map(([name,a])=>({name,expected:a.sha,actual:git(a.text),utf8_bytes:unescape(encodeURIComponent(a.text)).length}));
 check("Exact saved input identities",identities.every(x=>x.expected===x.actual),identities);
 const s=text("source"),api=obj("api"),audit=text("audit"),creation=obj("creation"),p=parse(s);
 check("Sole accepted Foundation import",eq(p.imports,["P196.Foundations.LychrelDigitSums"]),p.imports);
 check("Exact full27/5/11 public declarations",eq(p.endpoints.map(e=>e.explicit_argument_count),[27,5,11]),p.endpoints);
 check("Full API header correspondence",api.module===p.module&&api.source_blob===input.source.sha&&api.endpoints.length===3&&p.endpoints.every((e,i)=>e.name===api.endpoints[i].name&&e.explicit_argument_count===api.endpoints[i].explicit_arguments&&e.declaration===api.endpoints[i].full_type),api.endpoints);
 const starts=[...audit.matchAll(/^example\n/gm)].map(m=>m.index);
 const examples=starts.map((i,k)=>{const e=audit.indexOf(" := by",i),end=starts[k+1]??audit.length,body=audit.slice(e,end),call=/\n  exact (\S+) ([^\n]+)/.exec(body);return{header:audit.slice(i,e),qualified:call?.[1],args:call?.[2].trim().split(/\s+/)};});
 check("Three exact complete imported example headers",examples.length===3&&examples.every((e,i)=>e.header===p.endpoints[i].declaration.replace("theorem "+p.endpoints[i].name,"example")),examples);
 check("Three fully applied imported endpoint calls",examples.every((e,i)=>e.qualified===p.endpoints[i].qualified&&eq(e.args,p.endpoints[i].arguments)),examples.map(e=>({name:e.qualified,args:e.args})));
 check("Three source axiom prints",eq([...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),p.endpoints.map(e=>e.name)),p.endpoints.map(e=>e.name));
 const fields=/structure SixState where\n([\s\S]*?)\n  deriving/.exec(s)[1].split("\n").map(x=>x.trim().split(" : ")[0]);
 const expectedFields=["sPrevious","rPrevious","qPrevious","bPrevious","rPreviousLow","qPreviousLow","sLow","sHigh","rLow","rHigh","qLow","qHigh","aLow","aHigh","bLow","bHigh","pLow","pHigh"];
 check("Exact18 state field order",eq(fields,expectedFields)&&eq(fields,api.state_fields),fields);
 const defBody=name=>{const re=new RegExp("^def "+name+"\\b[\\s\\S]*? :=\\n([\\s\\S]*?)(?=\\n\\n)","m"),m=re.exec(s);if(!m)throw Error("Missing "+name);return m[1].trim();};
 const actual=["s (i-1)","r (i-1)","q (i-1)","b (i-1)","carry r (i-1)","carry q (i-1)","carry s i","carry s (S-i)","carry r i","carry r ((S+1)-i)","carry q i","carry q ((S+1)-i)","carry a i","carry a ((S+2)-i)","carry b i","carry b ((S+2)-i)","carry p i","carry p ((S+3)-i)"];
 check("Exact actual-state18 meanings",norm(defBody("actualSix"))===norm("⟨"+actual.join(",")+"⟩"),fields.map((field,i)=>({field,actual:actual[i]})));
 const funcs={sixR:"(x+z.sLow)%10+(z.sPrevious+z.sHigh)%10",sixQ:"(sixR z x+z.rLow)%10+(sixR z x+rn)%10",sixA:"(sixQ z x rn+z.qLow)%10+(z.qPrevious+z.qHigh)%10",sixB:"(sixA z x rn+z.aLow)%10+(sixA z x rn+an)%10",sixP:"(sixB z x rn an+z.bLow)%10+(z.bPrevious+z.bHigh)%10"};
 check("Five delayed/non-delayed coefficient formulas",Object.entries(funcs).every(([k,v])=>norm(defBody(k))===norm(v)),funcs);
 const next=["x","sixR z x","sixQ z x rn","sixB z x rn an","z.rLow","z.qLow","(x+z.sLow)/10","sn","(sixR z x+z.rLow)/10","rn","(sixQ z x rn+z.qLow)/10","qn","(sixA z x rn+z.aLow)/10","an","(sixB z x rn an+z.bLow)/10","bn","(sixP z x rn an+z.pLow)/10","pn"];
 check("Exact outgoing-state18 meanings",norm(defBody("nextSix"))===norm("⟨"+next.join(",")+"⟩"),fields.map((field,i)=>({field,next:next[i]})));
 const valid=["x ≤ 18","sn ≤ 1","rn ≤ 1","qn ≤ 1","an ≤ 1","bn ≤ 1","pn ≤ 1","z.sHigh = (x+sn)/10","z.rHigh = (sixR z x+rn)/10","z.qHigh = (sixQ z x rn+qn)/10","z.aHigh = (sixA z x rn+an)/10","z.bHigh = (sixB z x rn an+bn)/10","z.pHigh = (sixP z x rn an+pn)/10","(sixP z x rn an+z.pLow)%10+(sixP z x rn an+pn)%10 = out"];
 check("Exact14 valid-cell conditions",norm(defBody("ValidSixCell"))===norm(valid.join(" ∧ "))&&api.valid_cell_fields===14,valid);
 const rows=[["s","S","hs","hi"],["r","(S+1)","hr","hiRQ"],["q","(S+1)","hq","hiRQ"],["a","(S+2)","ha","hiAB"],["b","(S+2)","hb","hiAB"],["p","(S+3)","hp","hiP"]];
 check("All six actual carry frames",rows.every(([r,w,h,i])=>s.includes("carry_frame "+r+" "+w+" i "+h+" "+i)),rows);
 const edges=[["s","S","hs","hsG","hi","hsr","hiRQ","growing"],["r","(S+1)","hr","hrNG","hiRQ","hrq","hiRQ","nongrowing"],["q","(S+1)","hq","hqG","hiRQ","hqa","hiAB","growing"],["a","(S+2)","ha","haNG","hiAB","hab","hiAB","nongrowing"],["b","(S+2)","hb","hbG","hiAB","hbp","hiP","growing"]];
 check("Five SAME actual coefficient equations",edges.every(([r,w,h,c,i,join,j,clock])=>s.includes("("+clock+"_emission "+r+" "+w+" i "+h+" "+c+(clock==="growing"?" hi0":"")+" "+i+").symm.trans ("+join+" i "+j+")")),edges);
 check("Final NG output uses actual p clock",s.includes("(nongrowing_emission p (S+3) i hp hpNG hiP).symm"),"No guessed final output coefficient.");
 const highBounds=[["sn","s","S","hs"],["rn","r","(S+1)","hr"],["qn","q","(S+1)","hq"],["an","a","(S+2)","ha"],["bn","b","(S+2)","hb"],["pn","p","(S+3)","hp"]];
 check("All six reflected carry bounds retained",highBounds.every(([v,r,w,h])=>s.includes("have h"+v+" : "+v+" ≤ 1 := carry_bounded "+r+" "+w+" "+h+".2.2.1 _ (by omega)")),highBounds);
 check("Complete next-state transfer uses all six low recurrences",s.includes("simp only [actualSix, z, Nat.add_sub_cancel,\n      hSFrame.1, hRFrame.1, hQFrame.1, hAFrame.1, hBFrame.1, hPFrame.1]"),"Four previous coefficients, two previous low carries, twelve next low/high coordinates.");
 check("Odd source centre has no extra clock or output hypothesis",eq(p.endpoints[1].arguments,["s","S","i","hs","hS"]),p.endpoints[1].declaration);
 check("Later centre has no guessed coefficient or p admissibility premise",eq(p.endpoints[2].arguments,["r","q","a","b","p","m","hm","hr","hq","ha","hb"]),p.endpoints[2].declaration);
 let fwd=creation.before;
 for(const st of creation.stages){if(fwd.slice(st.offset,st.offset+st.old.length)!==st.old)throw Error("Forward span");fwd=fwd.slice(0,st.offset)+st.new+fwd.slice(st.offset+st.old.length);}
 let rev=fwd;
 for(const st of [...creation.stages].reverse()){if(rev.slice(st.offset,st.offset+st.new.length)!==st.new)throw Error("Inverse span");rev=rev.slice(0,st.offset)+st.old+rev.slice(st.offset+st.new.length);}
 check("Full source creation and inverse",fwd===s&&rev===creation.before&&creation.before===""&&creation.source===input.source.sha,{stages:creation.stages.length,forward_git:git(fwd),reverse:rev});
 const forbidden=/(?<![\w.'])(?:sorry|admit|native_decide|run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)(?![\w'])|^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?axiom\s|set_option\s+debug\.|@\[\s*extern/m;
 check("Ordinary source without admitted/meta constructs",!forbidden.test(mask(s)),{native:false,finite_census:false});
 return {schema:"p196-six-row-geometry-independent-mechanical-v1",status:"SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,identities,field_map:fields.map((field,i)=>({field,actual:actual[i],next:next[i]})),valid_cell:valid,coefficient_formulas:funcs,audit_scope:{complete_examples:3,fully_applied_arguments:[27,5,11],source_axiom_prints:3,imported_axiom_prints:0},execution:{native:false,ref:false,provider:false,payload:false,census:false,fixed_control_reexecution:false}};
}
