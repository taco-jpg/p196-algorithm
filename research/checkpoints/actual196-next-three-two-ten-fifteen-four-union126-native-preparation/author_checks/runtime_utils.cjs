"use strict";
module.exports=(function(){
function canon(value){const order=v=>Array.isArray(v)?v.map(order):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,order(v[k])])):v;return JSON.stringify(order(value)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function J(value){return JSON.stringify(value,null,2)+"\n";}
function clone(value){return JSON.parse(JSON.stringify(value));}
function literal(body,name){const at=body.indexOf(name+"=")>=0?body.indexOf(name+"="):body.indexOf(name+" =");if(at<0)throw Error("Missing literal "+name);const start=body.indexOf("=",at)+1;let p=start;while(/\s/.test(body[p]))p++;const first=body[p];if(first!=="{"&&first!=="[")throw Error("Not JSON "+name);let depth=0,quote=false,esc=false;for(let i=p;i<body.length;i++){const c=body[i];if(quote){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')quote=false;}else if(c==='"')quote=true;else if(c==="{"||c==="[")depth++;else if(c==="}"||c==="]"){depth--;if(depth===0)return {start:p,end:i+1,raw:body.slice(p,i+1),value:JSON.parse(body.slice(p,i+1))};}}throw Error("Unclosed "+name);}
function blocks(body){const m=[...body.matchAll(/^(?:def|class)\s+([A-Za-z_]\w*)[^\n]*\n/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],body.slice(x.index,i+1<m.length?m[i+1].index:body.length)]));}
function methods(body){const c=blocks(body).NativeGate;if(!c)throw Error("NativeGate missing");const m=[...c.matchAll(/^    def\s+([A-Za-z_]\w*)[^\n]*\n/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],c.slice(x.index,i+1<m.length?m[i+1].index:c.length)]));}
function frame(body,before,after,label){if(before===after)throw Error("Empty frame "+label);const count=body.split(before).length-1;if(count!==1)throw Error("Nonunique frame "+label+" "+count);return {body:body.replace(before,after),frame:{label,before,after,count}};}
return {canon,J,clone,literal,blocks,methods,frame};
})();
