function SeamLiteralPredicate(text,env,record){
 const ts=[];let p=0;
 while(p<text.length){if(/\s/.test(text[p])){p++;continue;}
  if(text[p]==='"'||text[p]==="'"){const q=text[p],start=p++;let escaped=false;while(p<text.length){const c=text[p++];if(escaped){escaped=false;continue;}if(c==="\\"){escaped=true;continue;}if(c===q)break;}const raw=text.slice(start,p);if(q!=='"')throw Error("Only exact JSON-style string literals are expected");ts.push({kind:"value",value:JSON.parse(raw),raw});continue;}
  const n=/^-?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?/.exec(text.slice(p));if(n){ts.push({kind:"value",value:Number(n[0]),raw:n[0]});p+=n[0].length;continue;}
  const id=/^[A-Za-z_][A-Za-z_0-9]*/.exec(text.slice(p));if(id){ts.push({kind:"word",raw:id[0]});p+=id[0].length;continue;}
  const op=/^(?:==|!=|<=|>=|[()[\]{},:+<>])/.exec(text.slice(p));if(op){ts.push({kind:"op",raw:op[0]});p+=op[0].length;continue;}throw Error("Unsupported token "+text.slice(p,p+30));
 }
 let i=0;const canon=x=>JSON.stringify(x,(_,v)=>v instanceof Set?Array.from(v).sort():v),eq=(a,b)=>{if(a instanceof Set&&b instanceof Set)return a.size===b.size&&[...a].every(x=>b.has(x));const stable=x=>Array.isArray(x)?x.map(stable):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x);return JSON.stringify(stable(a))===JSON.stringify(stable(b));};
 const take=s=>{if(ts[i]?.raw!==s)throw Error("Expected "+s+" at "+i+" got "+ts[i]?.raw);i++;},peek=s=>ts[i]?.raw===s;
 function atom(){const t=ts[i++];if(!t)throw Error("Missing literal");let v;
  if(t.kind==="value")v=t.value;
  else if(t.raw==="True")v=true;else if(t.raw==="False")v=false;else if(t.raw==="None")v=null;
  else if(t.raw==="("){v=and();take(")");}
  else if(t.raw==="["){v=[];if(!peek("]"))while(true){v.push(and());if(!peek(","))break;i++;if(peek("]"))break;}take("]");}
  else if(t.raw==="{"){v={};if(!peek("}"))while(true){const k=and();take(":");v[k]=and();if(!peek(","))break;i++;if(peek("}"))break;}take("}");}
  else if((t.raw==="set"||t.raw==="len")&&peek("(")){i++;const arg=and();take(")");const a=Array.isArray(arg)?arg:Object.keys(arg);v=t.raw==="set"?new Set(a):a.length;}
  else {if(!Object.hasOwn(env,t.raw))throw Error("Unknown fixed identifier "+t.raw);v=env[t.raw];}
  while(peek("[")){i++;const k=and();take("]");if(v===null||typeof v!=="object"||!Object.hasOwn(v,k))throw Error("Missing fixed field "+k);v=v[k];}return v;
 }
 function plus(){let v=atom();while(peek("+")){i++;v+=atom();}return v;}
 function compare(){const start=i;let left=plus(),valid=true,used=false;while(["==","!=","is","<",">","<=",">="].includes(ts[i]?.raw)){let op=ts[i++].raw;const right=plus();used=true;const ok=op==="=="||op==="is"?eq(left,right):op==="!="?!eq(left,right):op==="<"?left<right:op===">"?left>right:op==="<="?left<=right:left>=right;valid=valid&&ok;left=right;}
  if(used){record?.({expression:ts.slice(start,i).map(t=>t.raw).join(" "),pass:valid});return valid;}return left;
 }
 function and(){let v=compare();while(peek("and")){i++;const r=compare();v=Boolean(v)&&Boolean(r);}return v;}
 const out=and();if(i!==ts.length)throw Error("Unconsumed predicate tokens "+ts.slice(i).map(x=>x.raw).join(" "));return out;
}
