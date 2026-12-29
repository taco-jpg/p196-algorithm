function deriveFixed627Wrapper(input,G){
 const defs=function definitions(source){
 const boundaries=[];let quote=null,triple=false,escape=false,depth=0,pos=0;
 const lines=source.split(/(?<=\n)/);
 for(const line of lines){
  if(quote===null&&depth===0&&/^[^\s#]/.test(line))boundaries.push({start:pos,text:line});
  for(let i=0;i<line.length;i++){
   const c=line[i];if(quote!==null){if(escape){escape=false;continue;}if(c==="\\"){escape=true;continue;}if(triple){if(line.slice(i,i+3)===quote.repeat(3)){quote=null;triple=false;i+=2;}}else if(c===quote)quote=null;continue;}
   if(c==="#")break;if(c==='"'||c==="'"){quote=c;triple=line.slice(i,i+3)===c.repeat(3);if(triple)i+=2;continue;}
   if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;
  }pos+=line.length;
 }
 const rows=[];
 for(let k=0;k<boundaries.length;k++){
  const m=/^def ([A-Za-z_][A-Za-z0-9_]*)\(/.exec(boundaries[k].text);if(!m)continue;
  const start=boundaries[k].start;let end=k+1<boundaries.length?boundaries[k+1].start:source.length;
  let body=source.slice(start,end).trimEnd();
  while(/(?:^|\n)#[^\n]*$/.test(body))body=body.slice(0,body.lastIndexOf("\n")).trimEnd();
  end=start+body.length;let level=0,q=null,e=false,he=-1;
  for(let j=start;j<end;j++){const c=source[j];if(q){if(e)e=false;else if(c==="\\")e=true;else if(c===q)q=null;continue;}if(c==='"'||c==="'"){q=c;continue;}if("([{".includes(c))level++;else if(")]}".includes(c))level--;else if(c===":"&&level===0){he=j+1;break;}}
  if(he<0)throw Error("Missing header "+m[1]);
  rows.push({name:m[1],start_utf16:start,header_end_utf16:he,end_utf16:end,header:source.slice(start,he),body});
 }
 return rows;
};
 const read=function readAssignment(source,name){
 if(!/^[A-Za-z_][A-Za-z0-9_]*$/.test(name))throw Error("Invalid assignment name");
 const pattern=new RegExp("^"+name+"[ \\t]*=","gm"), hits=[...source.matchAll(pattern)];
 if(hits.length!==1)throw Error("Expected one top-level assignment: "+name);
 let at=hits[0].index+hits[0][0].length;
 const initial=at;
 function ws(){for(;;){while(/\s/.test(source[at]??"")&&at<source.length)at++;if(source[at]==="#"){while(at<source.length&&source[at]!=="\n")at++;continue;}break;}}
 function str(){
  const quote=source[at++];let out="";
  if(source.slice(at,at+2)===quote.repeat(2))throw Error("Triple-quoted literal is outside fixed metadata subset");
  while(at<source.length){
   let c=source[at++];if(c===quote)return out;
   if(c!=="\\"){if(c==="\n"||c==="\r")throw Error("Unescaped newline in Python literal");out+=c;continue;}
   c=source[at++];const simple={n:"\n",r:"\r",t:"\t",b:"\b",f:"\f",v:"\v",a:"\x07","\\":"\\","'":"'",'"':'"'};
   if(Object.hasOwn(simple,c)){out+=simple[c];continue;}
   if(c==="\n")continue;
   const count=c==="x"?2:c==="u"?4:c==="U"?8:0;
   if(count){const hex=source.slice(at,at+count);if(!new RegExp("^[0-9a-fA-F]{"+count+"}$").test(hex))throw Error("Invalid escaped code point");const cp=parseInt(hex,16);if(cp>0x10ffff)throw Error("Invalid code point");out+=String.fromCodePoint(cp);at+=count;continue;}
   if(/[0-7]/.test(c??"")){let oct=c;while(oct.length<3&&/[0-7]/.test(source[at]??""))oct+=source[at++];out+=String.fromCharCode(parseInt(oct,8));continue;}
   throw Error("Unsupported Python escape");
  }throw Error("Unclosed Python string");
 }
 function val(){
  ws();const c=source[at];
  if(c==="'"||c==='"')return str();
  if(c==="["||c==="("){const close=c==="["?"]":")";at++;const a=[];ws();if(source[at]===close){at++;return a;}for(;;){a.push(val());ws();if(source[at]===close){at++;return a;}if(source[at++]!==",")throw Error("Expected literal separator");ws();if(source[at]===close){at++;return a;}}}
  if(c==="{"){at++;const a={};ws();if(source[at]==="}"){at++;return a;}for(;;){const key=val();if(typeof key!=="string")throw Error("Fixed metadata dictionary keys must be strings");ws();if(source[at++]!==":")throw Error("Expected dictionary colon");if(Object.hasOwn(a,key))throw Error("Duplicate fixed metadata key");Object.defineProperty(a,key,{value:val(),writable:true,enumerable:true,configurable:true});ws();if(source[at]==="}"){at++;return a;}if(source[at++]!==",")throw Error("Expected dictionary separator");ws();if(source[at]==="}"){at++;return a;}}}
  for(const [word,v]of[["True",true],["False",false],["None",null]])if(source.slice(at,at+word.length)===word&&!/[A-Za-z0-9_]/.test(source[at+word.length]??"")){at+=word.length;return v;}
  const number=/^[+-]?(?:0[xX][0-9A-Fa-f]+|0[bB][01]+|0[oO][0-7]+|(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)/.exec(source.slice(at));
  if(number){const raw=number[0],n=Number(raw);if(!Number.isFinite(n)||(!/[.eE]/.test(raw)&&!Number.isSafeInteger(n)))throw Error("Unsafe literal number");at+=raw.length;return n;}
  throw Error("Nonliteral Python expression is not an eligible fixed metadata assignment: "+name);
 }
 const value=val(),end=at;
 while(source[at]===" "||source[at]==="\t")at++;
 if(source[at]==="#")while(at<source.length&&source[at]!=="\n")at++;
 if(at<source.length&&source[at]!=="\n"&&source[at]!=="\r")throw Error("Trailing expression after fixed literal: "+name);
 return {name,start_utf16:initial,end_utf16:end,expression:source.slice(initial,end),value};
};
 const py=function py(value,indent=0){
 if(value===null)return "None";if(value===true)return "True";if(value===false)return "False";
 if(typeof value==="string")return JSON.stringify(value);if(typeof value==="number")return String(value);
 const pad=" ".repeat(indent),child=" ".repeat(indent+2);
 if(Array.isArray(value))return value.length?"[\n"+value.map(x=>child+py(x,indent+2)).join(",\n")+"\n"+pad+"]":"[]";
 return Object.keys(value).length?"{\n"+Object.entries(value).map(([k,v])=>child+JSON.stringify(k)+": "+py(v,indent+2)).join(",\n")+"\n"+pad+"}":"{}";
};
 const derive=function derivePositionedText(base,edits,G){
 if(typeof base!=="string"||!Array.isArray(edits)||!G||typeof G.textPin!=="function")throw Error("Complete source, selected spans and integrity helper required");
 const selected=edits.map((e,index)=>({...e,index})).sort((a,b)=>a.start_utf16-b.start_utf16||a.end_utf16-b.end_utf16);
 let oldAt=0,newAt=0,current="",previousEnd=0;const groups=[];
 for(const e of selected){
  if(!Number.isInteger(e.start_utf16)||!Number.isInteger(e.end_utf16)||e.start_utf16<previousEnd||e.end_utf16<e.start_utf16||e.end_utf16>base.length)throw Error("Overlapping or invalid edit span: "+e.id);
  if(typeof e.before!=="string"||typeof e.after!=="string"||base.slice(e.start_utf16,e.end_utf16)!==e.before)throw Error("Exact old span mismatch: "+e.id);
  if(e.before===e.after)throw Error("No-op group is not a disclosed change: "+e.id);
  const unchanged=base.slice(oldAt,e.start_utf16);current+=unchanged;newAt+=unchanged.length;
  groups.push({id:e.id,kind:e.kind??"fixed_text",baseline_start_utf16:e.start_utf16,baseline_end_utf16:e.end_utf16,current_start_utf16:newAt,current_end_utf16:newAt+e.after.length,before:e.before,after:e.after,before_pin:G.textPin(e.before),after_pin:G.textPin(e.after)});
  current+=e.after;newAt+=e.after.length;oldAt=e.end_utf16;previousEnd=e.end_utf16;
 }
 current+=base.slice(oldAt);
 let reversed=current;for(const e of [...groups].reverse()){
  if(reversed.slice(e.current_start_utf16,e.current_end_utf16)!==e.after)throw Error("Selected current span mismatch: "+e.id);
  reversed=reversed.slice(0,e.current_start_utf16)+e.before+reversed.slice(e.current_end_utf16);
 }
 if(reversed!==base)throw Error("Complete inverse did not recover baseline bytes");
 let forwarded=base;for(const e of [...groups].reverse()){
  if(forwarded.slice(e.baseline_start_utf16,e.baseline_end_utf16)!==e.before)throw Error("Selected baseline span mismatch");
  forwarded=forwarded.slice(0,e.baseline_start_utf16)+e.after+forwarded.slice(e.baseline_end_utf16);
 }
 if(forwarded!==current)throw Error("Complete forward derivation mismatch");
 return {source:current,inverse:{schema:"p196.e8-exact-positioned-text-inverse.v1",baseline:G.textPin(base),current:G.textPin(current),groups,forward_full_bytes_equal:true,reverse_full_bytes_equal:true,scope:"Selected UTF-16 spans; unselected prefix occurrences retained verbatim."}};
};
 const functionEdits=function completeFunctionEdits(base,replacements,definitionReader){
 const defs=definitionReader(base), byName=new Map(defs.map(x=>[x.name,x]));
 if(byName.size!==defs.length)throw Error("Duplicate top-level definition");
 return Object.entries(replacements).map(([name,after])=>{
  const row=byName.get(name);if(!row)throw Error("Missing exact baseline definition: "+name);
  return {id:"complete_function:"+name,kind:"complete_function",start_utf16:row.start_utf16,end_utf16:row.end_utf16,before:row.body,after:after.trimEnd()};
 });
};
 const base=input.baseline;let edits=functionEdits(base,input.functions,defs);
 for(const [name,value]of Object.entries(input.constants)){const old=read(base,name);if(JSON.stringify(old.value)===JSON.stringify(value))throw Error("No-op constant "+name);edits.push({id:"constant:"+name,kind:"fixed_binding",start_utf16:old.start_utf16,end_utf16:old.end_utf16,before:old.expression,after:" "+py(value)});}
 for(const name of input.remove_unused){const old=read(base,name),start=base.lastIndexOf("\n",old.start_utf16)+1,end=base.indexOf("\n",old.end_utf16)+1;edits.push({id:"remove_unselected:"+name,kind:"remove_unselected_single_result_global",start_utf16:start,end_utf16:end,before:base.slice(start,end),after:""});}
 const docStart=base.indexOf('"""'),docEnd=base.indexOf('"""',docStart+3)+3;edits.push({id:"module_scope",kind:"description",start_utf16:docStart,end_utf16:docEnd,before:base.slice(docStart,docEnd),after:'"""'+input.docstring+'"""'});
 const key='    "accepted_parent", "expected_result", "approvals", "limits"}',at=base.indexOf(key);if(at<0||base.indexOf(key,at+1)>=0)throw Error("Plan keys region");edits.push({id:"plan_keys",kind:"explicit_fixed_sibling_schema",start_utf16:at,end_utf16:at+key.length,before:key,after:'    "accepted_parent", "expected_result", "approvals", "limits", "child_intakes"}'});
 const anchor="DEADLINE = None",pos=base.indexOf(anchor);if(pos<0||base.indexOf(anchor,pos+1)>=0)throw Error("Insertion anchor");const extra=Object.entries(input.additions).map(([name,value])=>name+" = "+py(value)).join("\n")+"\n";edits.push({id:"fixed_original_sibling_bindings",kind:"new_fixed_metadata_constants",start_utf16:pos,end_utf16:pos,before:"",after:extra});
 return derive(base,edits,G);
}
