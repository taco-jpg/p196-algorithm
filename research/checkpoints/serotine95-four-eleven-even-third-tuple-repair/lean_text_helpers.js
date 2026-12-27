function makeSourceReviewHelpers() {
  function masked(text) {
    let out="", block=0, line=false, quoted=false, escape=false;
    for(let i=0;i<text.length;i++){
      const c=text[i], n=text[i+1];
      if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
      if(block){if(c==="/"&&n==="-"){block++;out+="  ";i++;}else if(c==="-"&&n==="/"){block--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
      if(quoted){out+=c;if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quoted=false;continue;}
      if(c==='"'){quoted=true;out+=c;}else if(c==="-"&&n==="-"){line=true;out+="  ";i++;}else if(c==="/"&&n==="-"){block=1;out+="  ";i++;}else out+=c;
    }
    if(block||quoted)throw Error("Unclosed source comment or string");return out;
  }
  function declarationList(text, names=null) {
    const clean=masked(text),marks=[...clean.matchAll(/^(private\s+)?(theorem|lemma|def)\s+([A-Za-z_][A-Za-z_0-9']*)/gm)];
    return marks.map((m,i)=>{
      if(names&&!names.includes(m[3]))return null;
      const start=m.index, nameEnd=start+m[0].length;
      const assign=clean.indexOf(":=",nameEnd);
      const next=marks[i+1]?.index??clean.length;
      if(assign<0||assign>=next)throw Error("Missing declaration assignment");
      const candidates=[next,...[...clean.slice(assign+2,next).matchAll(/^(?:#print axioms\b|end\b)/gm)].map(x=>assign+2+x.index)];
      const end=Math.min(...candidates);
      return{name:m[3],private:!!m[1],kind:m[2],start,end,raw_type:text.slice(nameEnd,assign),body:text.slice(assign+2,end),whole:text.slice(start,end)};
    }).filter(Boolean);
  }
  function binderInfo(raw) {
    let i=0;const binders=[],arguments=[];
    while(i<raw.length){while(/\s/.test(raw[i]??""))i++;if(raw[i]!=="(")break;
      const start=i;let depth=0,colon=-1;for(;i<raw.length;i++){const c=raw[i];if(c==="(")depth++;if(c===")"&&--depth===0){i++;break;}if(c===":"&&depth===1&&colon<0)colon=i;}
      if(depth!==0||colon<0)throw Error("Malformed explicit binder");
      const names=raw.slice(start+1,colon).trim().split(/\s+/);arguments.push(...names);binders.push({names,text:raw.slice(start,i)});
    }
    while(/\s/.test(raw[i]??""))i++;if(raw[i]!==":")throw Error("Missing result colon");return{arguments,binders,parameter_text:raw.slice(0,i),result:raw.slice(i+1).trim()};
  }
  function auditList(text) {
    const clean=masked(text),marks=[...clean.matchAll(/^example\b/gm)];
    return marks.map((m,i)=>{const start=m.index+m[0].length,assign=clean.indexOf(":=",start);const next=marks[i+1]?.index??clean.length;const print=clean.indexOf("\n#print axioms",assign);const end=print>=0&&print<next?print:next;return{raw_type:text.slice(start,assign),body:text.slice(assign+2,end)};});
  }
  function normalize(s){return (s.match(/[A-Za-z_][A-Za-z_0-9']*|\d+|[^\s]/gu)||[]).join(" ");}
  function instantiate(s,map){return s.replace(/\b[A-Za-z_][A-Za-z_0-9']*\b/g,t=>Object.prototype.hasOwnProperty.call(map,t)?map[t]:t);}
  function timeNormalize(s){return s.replace(/\(\s*\(\s*k\s*-\s*1\s*\)\s*-\s*1\s*\)/g,"(k-2)").replace(/\(\s*\(\s*k\s*-\s*1\s*\)\s*-\s*2\s*\)/g,"(k-3)");}
  function inspectTypes(source,audit){const declarations=declarationList(source),publics=declarations.filter(x=>!x.private),examples=auditList(audit);return{declarations,publics,examples,binders:publics.map(x=>binderInfo(x.raw_type))};}
  function fields(s){return s.split(/\s*∧\s*/).map(x=>x.trim()).filter(Boolean);}
  function leafChanges(a,b,path=""){const out=[];if(a===b)return out;if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){for(const k of [...new Set([...Object.keys(a),...Object.keys(b)])].sort())out.push(...leafChanges(a[k],b[k],path?path+"."+k:k));return out;}if(JSON.stringify(a)!==JSON.stringify(b))out.push({path,before:a===undefined?null:a,after:b===undefined?null:b,before_present:a!==undefined,after_present:b!==undefined});return out;}
  return{masked,declarationList,binderInfo,auditList,normalize,instantiate,timeNormalize,inspectTypes,fields,leafChanges};
}
