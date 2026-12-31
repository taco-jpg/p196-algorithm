function mask(s) {
  let out="", block=0, line=false, str=false, esc=false;
  for(let i=0;i<s.length;i++){
    const c=s[i], n=s[i+1];
    if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
    if(block){if(c==="/"&&n==="-"){block++;out+="  ";i++;}else if(c==="-"&&n==="/"){block--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
    if(str){out+=c==="\n"?"\n":" ";if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')str=false;continue;}
    if(c==="-"&&n==="-"){line=true;out+="  ";i++;continue;}
    if(c==="/"&&n==="-"){block=1;out+="  ";i++;continue;}
    if(c==='"'){str=true;out+=" ";continue;}out+=c;
  }
  if(block||str)throw Error("Unterminated comment/string");
  return out;
}
function norm(s){return mask(s).replace(/\s+/g,"").trim();}
function trimMasked(s){const m=mask(s);let a=0,b=m.length;while(a<b&&/\s/.test(m[a]))a++;while(b>a&&/\s/.test(m[b-1]))b--;return s.slice(a,b);}
function splitTop(s,token){
  const m=mask(s),st=[],pairs={"(":")","[":"]","{":"}","⟨":"⟩"},end=new Set(Object.values(pairs)),out=[];let at=0;
  for(let i=0;i<m.length;i++){const c=m[i];if(pairs[c])st.push(pairs[c]);else if(end.has(c)){if(st.pop()!==c)throw Error("Delimiter mismatch at "+i);}else if(st.length===0&&m.startsWith(token,i)){out.push(s.slice(at,i));at=i+token.length;i+=token.length-1;}}
  if(st.length)throw Error("Unclosed delimiter");
  out.push(s.slice(at));return out;
}
function outerIndex(s,token){const a=splitTop(s,token);return a.length>1?a[0].length:-1;}
function unparen(s){s=trimMasked(s);if(s[0]!=="(")return s;const m=mask(s);let d=0;for(let i=0;i<m.length;i++){if(m[i]==="(")d++;if(m[i]===")")d--;if(d===0&&i<m.length-1)return s;}return trimMasked(s.slice(1,-1));}
function commands(s){
 const m=mask(s),re=/^(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:(?:def|theorem|lemma|axiom|opaque|abbrev|inductive|structure|instance)\s+[A-Za-z0-9_'.]+|example\b|#print\b|end\b|namespace\b|section\b|open\b|import\b|set_option\b|macro\b|syntax\b|elab\b)/gm;
 const rows=Array.from(m.matchAll(re));return rows.map((x,i)=>({start:x.index,text:trimMasked(s.slice(x.index,i+1<rows.length?rows[i+1].index:s.length))}));
}
function declarations(s){
 const out=[];for(const c of commands(s)){const re=/^((?:(?:private|protected|noncomputable|unsafe|partial)\s+)*)(def|theorem|lemma|axiom|opaque|abbrev|inductive|structure|instance)\s+([A-Za-z0-9_'.]+)\b/.exec(c.text);if(!re)continue;
 const tail=c.text.slice(re[0].length),j=outerIndex(tail,":=");
 out.push({...c,modifiers:re[1].trim().split(/\s+/).filter(Boolean),kind:re[2],name:re[3],signature:trimMasked(j<0?tail:tail.slice(0,j)),body:j<0?null:trimMasked(tail.slice(j+2)),header:trimMasked(j<0?c.text:c.text.slice(0,re[0].length+j))});
 }return out;
}
function decl(s,name){const hits=declarations(s).filter(x=>x.name===name);if(hits.length!==1)throw Error("Nonunique declaration "+name+" count "+hits.length);return hits[0];}
function existential(s){
 const i=outerIndex(s,"∃");if(i<0)throw Error("No outer existential");
 const rem=s.slice(i+1),j=outerIndex(rem,",");if(j<0)throw Error("No existential comma");
 return {prefix:trimMasked(s.slice(0,i)),binders:trimMasked(rem.slice(0,j)),body:trimMasked(rem.slice(j+1))};
}
function imports(s){return Array.from(mask(s).matchAll(/^import\s+([^\n]+)/gm)).flatMap(m=>m[1].trim().split(/\s+/));}
function prints(s){return Array.from(mask(s).matchAll(/^#print\s+axioms\s+([A-Za-z0-9_'.]+)/gm)).map(x=>x[1]);}
return {mask,norm,trimMasked,splitTop,outerIndex,unparen,commands,declarations,decl,existential,imports,prints};