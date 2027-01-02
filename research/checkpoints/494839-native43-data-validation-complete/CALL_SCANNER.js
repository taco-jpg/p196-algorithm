function scanNative43SelectedCallClosure(controllerRaw,checkerRaw,H){
  const parts=[],spans=[];let i=0,cursor=0,strings=0,comments=0,fstrings=0;
  while(i<controllerRaw.length){
    const ch=controllerRaw[i];
    if(ch==="#"){let e=controllerRaw.indexOf("\n",i);if(e<0)e=controllerRaw.length;parts.push(controllerRaw.slice(cursor,i),controllerRaw.slice(i,e).replace(/[^\n]/g," "));cursor=e;i=e;comments++;continue;}
    if(ch==="'"||ch==='"'){
      let start=i,prefix="";const pm=controllerRaw.slice(Math.max(0,i-3),i).match(/(?:^|[^A-Za-z0-9_])([rRuUbBfF]{1,2})$/);
      if(pm){prefix=pm[1];start=i-prefix.length;}
      const triple=controllerRaw.slice(i,i+3)===ch.repeat(3),sep=triple?ch.repeat(3):ch;let e=i+sep.length,closed=false;
      while(e<controllerRaw.length){if(controllerRaw[e]==="\\"){e+=2;continue;}if(controllerRaw.slice(e,e+sep.length)===sep){e+=sep.length;closed=true;break;}e++;}
      if(!closed)throw Error("Unterminated lexical string at "+i);
      parts.push(controllerRaw.slice(cursor,start),controllerRaw.slice(start,e).replace(/[^\n]/g," "));spans.push({start,end:e,prefix,triple});strings++;if(/f/i.test(prefix))fstrings++;cursor=e;i=e;continue;
    }i++;
  }
  parts.push(controllerRaw.slice(cursor));const masked=parts.join("");if(masked.length!==controllerRaw.length)throw Error("lexical offset preservation");
  const parseList=(name)=>{const m=checkerRaw.match(new RegExp("^"+name+" = ([\\s\\S]*?)(?=\\n[A-Z_]+ =|\\n\\ndef )","m"));if(!m)throw Error(name);return [...m[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);};
  const funcs=parseList("FUNCTIONS"),builtins=parseList("BUILTINS"),methods=new Set(parseList("ALLOWED_METHODS")),allowed=new Set([...funcs,...builtins,"api_json"]);
  const defs=[...masked.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(m=>({name:m[1],start:m.index}));
  const keywords=new Set(["if","elif","while","for","return","yield","assert","raise","except","with","not","and","or","in","is","lambda","class","def","del","import","from","as","pass","break","continue","try","finally","else","async","await","global","nonlocal"]);
  const rows=[],unapproved=[],indirect=[];
  for(const name of funcs){
    const matches=defs.filter(x=>x.name===name);if(matches.length!==1)throw Error("one selected definition "+name);
    const at=matches[0].start,next=defs.find(x=>x.start>at),end=next?next.start:controllerRaw.length,text=controllerRaw.slice(at,end).replace(/\n+$/,""),code=masked.slice(at,at+text.length),calls=[];let lineCursor=0,lineValue=controllerRaw.slice(0,at).split("\n").length;
    for(const m of code.matchAll(/\b([A-Za-z_][A-Za-z0-9_]*)\s*\(/g)){
      const call=m[1],p=m.index;let previous=p-1;while(previous>=0&&/\s/.test(code[previous]))previous--;const last=previous>=0?code[previous]:"";lineValue+=code.slice(lineCursor,p).split("\n").length-1;lineCursor=p;
      if(code.slice(Math.max(0,p-12),p).match(/\bdef\s*$/))continue;
      if(keywords.has(call))continue;
      const kind=last==="."?"method":"name",line=lineValue;
      const good=kind==="name"?allowed.has(call):methods.has(call)||call==="index";
      const row={kind,name:call,line,allowed:good,qualification:call==="index"?"REQUIRES_EXACT_FOUR_SHAPE_AST_GUARD":null};calls.push(row);if(!good)unapproved.push({function:name,...row});
    }
    for(const m of code.matchAll(/[\]\)][ \t]*\(/g))indirect.push({function:name,offset:at+m.index,shape:m[0]});
    const sf=spans.filter(s=>s.start>=at&&s.end<=at+text.length&&/f/i.test(s.prefix));
    rows.push({name,source_pin:H.textPin(text),start_utf16:at,end_utf16:at+text.length,call_count:calls.length,name_calls:[...new Set(calls.filter(x=>x.kind==="name").map(x=>x.name))].sort(),method_calls:[...new Set(calls.filter(x=>x.kind==="method").map(x=>x.name))].sort(),formatted_strings:sf.length,calls});
  }
  return{schema:"P196_NATIVE43_SELECTED_CALL_CLOSURE_LEXICAL_REVIEW_V1",controller:H.textPin(controllerRaw),checker:H.textPin(checkerRaw),selected_functions:funcs,function_count:rows.length,allowed_name_calls:[...allowed].sort(),allowed_methods:[...methods].sort(),rows,call_count:rows.reduce((a,r)=>a+r.call_count,0),unapproved,indirect_call_shapes:indirect,selected_formatted_strings:rows.reduce((a,r)=>a+r.formatted_strings,0),masking:{comments,strings,formatted_strings_in_whole_controller:fstrings,preserves_length:true},qualification:"Complete selected-function text inspection with strings/comments masked; not a Python parser or executable AST proof. The unchanged actual harness must independently AST-check every selected function and evaluate all pinned predicates.",actual_invocations:0};
}
