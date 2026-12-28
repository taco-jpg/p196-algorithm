(function seventhIntakeSyntax(){
 function declarations(t){
  const starts=[...t.matchAll(/^([ \t]*)(?:(?:async[ \t]+)?def|class)[ \t]+([A-Za-z_]\w*)[ \t]*(?:\(|:)/gm)],result=[];
  for(const m of starts){const start=m.index,indent=m[1].length;let q=null,esc=false,depth=0,he=-1;
   for(let k=start;k<t.length;k++){const ch=t[k];if(q){if(esc)esc=false;else if(ch==="\\")esc=true;else if(ch===q)q=null;continue;}if(ch==="'"||ch==='"'){q=ch;continue;}if("([{".includes(ch))depth++;else if(")]}".includes(ch))depth--;else if(ch===":"&&depth===0){he=k+1;break;}}
   if(he<0)throw Error("Missing header end "+m[2]);
   let end=t.length,k=t.indexOf("\n",he)+1;while(k>0&&k<t.length){let n=t.indexOf("\n",k);if(n<0)n=t.length;const line=t.slice(k,n);if(line.trim()&&!line.trimStart().startsWith("#")&&/^[ \t]*/.exec(line)[0].length<=indent){end=k;break;}k=n<t.length?n+1:t.length;}
   result.push({kind:/^\s*(?:async\s+)?def\b/.test(m[0])?"function":"class",name:m[2],indent,start_utf16:start,header_end_utf16:he,end_utf16:end,header:t.slice(start,he),definition:t.slice(start,end)});
  }return result;
 }
 function pythonLiteral(text){let q=null,esc=false,out="";for(let i=0;i<text.length;){const c=text[i];if(q){out+=c;i++;if(esc)esc=false;else if(c==="\\")esc=true;else if(c===q)q=null;continue;}if(c==='"'){q=c;out+=c;i++;continue;}const m=/^(True|False|None)\b/.exec(text.slice(i));if(m){out+=({True:"true",False:"false",None:"null"})[m[1]];i+=m[1].length;}else{out+=c;i++;}}return JSON.parse(out);}
 function assignment(text,name){const m=text.match(new RegExp("^"+name+"[ \\t]*=[ \\t]*(.*)$","m"));if(!m)throw Error("Missing literal "+name);return pythonLiteral(m[1]);}
 function stable(x){if(Array.isArray(x))return "["+x.map(stable).join(",")+"]";if(x&&typeof x==="object")return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";return JSON.stringify(x);}
 return {declarations,pythonLiteral,assignment,stable};
})()