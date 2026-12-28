"use strict";
function parseNumberTokens(text){
 let i=0;const numbers={},ws=()=>{while(i<text.length&&/\s/.test(text[i]))i++;},esc=k=>String(k).replace(/~/g,"~0").replace(/\//g,"~1");
 function str(){const a=i++;while(i<text.length){const c=text[i++];if(c==='"')return JSON.parse(text.slice(a,i));if(c==="\\")i++;}throw Error("Unterminated JSON string");}
 function val(path,depth){if(depth>64)throw Error("JSON depth");ws();const c=text[i];if(c==='"')return str();if(c==="{"){i++;const o={};ws();if(text[i]==="}"){i++;return o;}for(;;){ws();if(text[i]!=='"')throw Error("Object key");const k=str();if(Object.hasOwn(o,k))throw Error("Duplicate key");ws();if(text[i++]!==":")throw Error("Colon");o[k]=val(path+"/"+esc(k),depth+1);ws();const end=text[i++];if(end==="}")return o;if(end!==",")throw Error("Object separator");}}if(c==="["){i++;const a=[];ws();if(text[i]==="]"){i++;return a;}for(;;){a.push(val(path+"/"+a.length,depth+1));ws();const end=text[i++];if(end==="]")return a;if(end!==",")throw Error("Array separator");}}for(const [literal,value]of [["null",null],["true",true],["false",false]])if(text.slice(i,i+literal.length)===literal){i+=literal.length;return value;}const m=/^-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/.exec(text.slice(i));if(!m)throw Error("JSON value");i+=m[0].length;const n=Number(m[0]);if(!Number.isFinite(n))throw Error("Finite number");numbers[path]=m[0];return n;}
 const value=val("",0);ws();if(i!==text.length)throw Error("JSON trailing content");return{value,numbers};
}
function pythonJson(value,numbers={},path="",depth=0){
 const esc=k=>String(k).replace(/~/g,"~0").replace(/\//g,"~1"),quote=s=>JSON.stringify(s).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0")),pad=n=>"  ".repeat(n);
 if(value===null)return"null";if(typeof value==="number")return numbers[path]??JSON.stringify(value);if(typeof value==="boolean")return value?"true":"false";if(typeof value==="string")return quote(value);
 if(Array.isArray(value))return value.length?"[\n"+value.map((x,k)=>pad(depth+1)+pythonJson(x,numbers,path+"/"+k,depth+1)).join(",\n")+"\n"+pad(depth)+"]":"[]";
 const ks=Object.keys(value).sort();return ks.length?"{\n"+ks.map(k=>pad(depth+1)+quote(k)+": "+pythonJson(value[k],numbers,path+"/"+esc(k),depth+1)).join(",\n")+"\n"+pad(depth)+"}":"{}";
}
module.exports={parseNumberTokens,pythonJson};
