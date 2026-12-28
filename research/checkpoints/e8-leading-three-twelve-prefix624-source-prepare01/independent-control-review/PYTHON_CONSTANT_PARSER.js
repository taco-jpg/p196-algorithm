function parseConstants(text){
  const end=text.indexOf("\ndef need("), head=text.slice(0,end), matches=[...head.matchAll(/^([A-Z][A-Z0-9_]*) = /gm)];
  const out={}, spans={};
  function convert(s){let r="",quote=null,escape=false;for(let i=0;i<s.length;){const c=s[i];if(quote){r+=c;i++;if(escape)escape=false;else if(c==="\\")escape=true;else if(c===quote)quote=null;continue;}if(c==='"'){quote=c;r+=c;i++;continue;}const m=s.slice(i).match(/^(True|False|None)\b/);if(m){r+=({True:"true",False:"false",None:"null"})[m[0]];i+=m[0].length;}else{r+=c;i++;}}return r;}
  for(let i=0;i<matches.length;i++){const m=matches[i],start=m.index+m[0].length,end=i+1<matches.length?matches[i+1].index:head.length,raw=head.slice(start,end).trimEnd();if(m[1]==="DEADLINE"){out[m[1]]=null;}else {try{out[m[1]]=JSON.parse(convert(m[1]==="PLAN_KEYS"?"["+raw.slice(1,-1)+"]":raw));}catch(e){throw new Error(m[1]+": "+e.message+"; first="+raw.slice(0,240));}}spans[m[1]]={start,end:start+raw.length,text:raw};}
  return {values:out,spans};
}
