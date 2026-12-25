function verifyBoundedIncomingSupport(inputs) {
  const {source, parent, api, audit, creation, foundation} = inputs;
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
  const fullHeader = function fullHeader(s,name){const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(s);if(!m)throw Error("Missing "+name);const end=s.indexOf(":= by",m.index);if(end<0)throw Error("Missing body "+name);return s.slice(m.index,end).trimEnd();};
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
  const maskLean = function maskLean(s){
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
  const git = s => { const b=unescape(encodeURIComponent(s)); return sha1("blob "+b.length+"\0"+b); };
  const eq = (a,b) => JSON.stringify(a)===JSON.stringify(b);
  const parsed=parse(source);
  const parentName="actual196_residual_growing_five_row_support";
  const newName="actual196_residual_growing_bounded_incoming_support";
  const oldHeader=fullHeader(parent,parentName), newHeader=fullHeader(source,newName);
  const endName="GrowingFiveRowClockCases r q a b p R Q A B L";
  const extensionAt=newHeader.indexOf(endName)+endName.length;
  const removed=newHeader.slice(0,extensionAt)+")";
  const headerPreserved=removed.replace("theorem "+newName,"theorem "+parentName)===oldHeader;
  const splitBody=s=>s.slice(s.indexOf("⟨")+1,s.indexOf("⟩")).split(",").map(x=>x.trim());
  const obtainAt=source.indexOf("  obtain ⟨hk77");
  const refineAt=source.indexOf("  refine ⟨hk77");
  const oldVector=splitBody(source.slice(obtainAt));
  const newVector=splitBody(source.slice(refineAt));
  const oldGrow=splitBody(source.slice(source.indexOf("  obtain ⟨haEntry")));
  const newGrow=splitBody(source.slice(source.indexOf("  refine ⟨haEntry")));
  const finalVector=splitBody(source.slice(source.lastIndexOf("  exact ⟨du")));
  const wantedFinal=["du","dt","ds","u","t","s","U","T","S",
    "hdu","hdt","hds","hrepU","hrepT","hrepS","hu","ht","hs",
    "hU4","hT4","hS4","hwUT","hut","hwTS","hts","hwSR","hsr",
    "hvu","hvt","hvs","hr0","hIncoming"];
  let current="";const stages=[];
  for(const st of creation.stages){
    const before=git(current);
    const oldExact=current.slice(st.offset,st.offset+st.old.length)===st.old;
    current=current.slice(0,st.offset)+st.new+current.slice(st.offset+st.old.length);
    stages.push({stage:st.stage,oldExact,beforeExact:before===st.before_computed_git,afterExact:git(current)===st.after_computed_git});
  }
  const forward=current===source;
  let inverseParts=true;
  for(const st of [...creation.stages].reverse()){
    inverseParts &&= current.slice(st.offset,st.offset+st.new.length)===st.new;
    current=current.slice(0,st.offset)+st.old+current.slice(st.offset+st.new.length);
  }
  const inverse=inverseParts&&current==="";
  const audits=[];let at=0;
  for(const e of api.endpoints){
    const start=audit.indexOf("example\n",at), stop=audit.indexOf(" := by",start);
    const hdr=audit.slice(start,stop).replace(/^example/,"theorem "+e.name);
    const application=audit.slice(stop+7).match(/\s*exact ([^\n]+)/)[1];
    const parserEndpoint=parsed.endpoints.find(x=>x.name===e.name);
    audits.push({name:e.name,apiExact:fullHeader(source,e.name)===e.full_type,
      auditExact:hdr===e.full_type,argumentCount:parserEndpoint.explicit_argument_count,
      applicationExact:application===e.qualified_name+" "+parserEndpoint.arguments.join(" ")});
    at=stop+7;
  }
  const nongrowth=[],growing=[],ngTarget={1:[],3:[],7:[],15:[]},gTarget={1:[],3:[],7:[]};
  const violations=[];
  for(let x=0;x<=18;x++) for(let h=0;h<=1;h++){
    const top=Math.floor((x+h)/10);
    if(top===0){
      const out=x%10+(x+h)%10;
      nongrowth.push({x,h,out});
      if(out!==2*x+h)violations.push({kind:"NG",x,h,out});
      if(x>0&&Object.prototype.hasOwnProperty.call(ngTarget,out))ngTarget[out].push({x,h});
    }
    if(top===1) for(let y=0;y<=9;y++){
      if(y+10*Math.floor(x/10)!==x+1)continue;
      growing.push({x,h,y});
      if(x!==y+9)violations.push({kind:"G",x,h,y});
      if(Object.prototype.hasOwnProperty.call(gTarget,y))gTarget[y].push({x,h});
    }
  }
  const lexical=maskLean(source);
  const forbidden=[...lexical.matchAll(/\b(sorry|admit|axiom|elab|run_cmd|run_elab|run_meta|unsafe|native_decide|by_contra|congrArg2)\b/g)].map(m=>m[0]);
  const helper=creation.copied_dependency.full_text.trimEnd();
  const foundationNames=["folded_carry_transition","folded_emission_no_overflow",
    "next_column_overflow_outer","carry_bounded","numeric196_width_bounds",
    "canonical_admissible","representation_next","decimalLength_of_canonical",
    "same_width_step_eq_iff_pair_sums","step_eq_word_value"];
  const foundationHeaders=foundationNames.map(name=>({name,full_type:fullHeader(foundation,name)}));
  return {
    sourceGit:git(source),sourceBytes:unescape(encodeURIComponent(source)).length,
    stages,fullForward:forward,fullInverse:inverse,
    fullPriorHeaderPreserved:headerPreserved,
    extension:newHeader.slice(extensionAt),
    parentVector:oldVector,retainedVector:newVector,
    parentVectorExact:oldVector.length===newVector.length&&eq(oldVector.slice(0,-1),newVector.slice(0,-1))&&oldVector.at(-1)==="hGrow"&&newVector.at(-1)==="?_",
    oldGrow,newGrow,growVectorExact:eq(newGrow.slice(0,-1),oldGrow)&&newGrow.at(-1)==="?_",
    finalVector,finalVectorExact:eq(finalVector,wantedFinal),
    copiedCanonicalHelperExact:source.includes(helper+"\n")&&parent.includes(helper+"\n"),
    audits,parsed,forbidden,foundationHeaders,
    prints:[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),
    scalar:{nongrowth,growing,ngTarget,gTarget,violations,allPass:violations.length===0,
      nongrowthSeven:eq(ngTarget[7],[{x:3,h:1}]),
      nongrowthThree:eq(ngTarget[3],[{x:1,h:1}]),
      nongrowthOneImpossible:ngTarget[1].length===0,
      nongrowthFifteen:eq(ngTarget[15],[{x:7,h:1}]),
      growthHeads:[1,3,7].every(y=>gTarget[y].length===2&&gTarget[y].every(z=>z.x===y+9))}
  };
}
