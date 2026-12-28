"use strict";
function lossless(text){
 let i=0, count=0;
 function ws(){while(/\s/.test(text[i]||"")&&i<text.length)i++;}
 function str(){const st=i++;while(i<text.length){if(text[i]==="\\"){i+=2;continue;}if(text[i++]==='"')return JSON.parse(text.slice(st,i));}throw Error("Unterminated string");}
 function val(){ws();const c=text[i];if(c==='"')return str();if(c==='{'||c==='['){i++;const o=c==='{'?{}:[];ws();if(text[i]===(c==='{'?'}':']')){i++;return o;}while(true){if(c==='{'){ws();const k=str();ws();if(text[i++]!==':')throw Error("Colon");if(Object.prototype.hasOwnProperty.call(o,k))throw Error("Duplicate");o[k]=val();}else o.push(val());ws();const d=text[i++];if(d===(c==='{'?'}':']'))break;if(d!==',')throw Error("Comma");}return o;}for(const [x,v] of [["true",true],["false",false],["null",null]])if(text.slice(i,i+x.length)===x){i+=x.length;return v;}const n=/^-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/.exec(text.slice(i));if(!n)throw Error("Number at "+i);i+=n[0].length;count++;return {__number_token:n[0]};}
 const value=val();ws();if(i!==text.length)throw Error("Trailing JSON");return {value,count};
}
function pyString(s){return JSON.stringify(s).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function pyDump(v,n=0){
 if(v===null)return "null";if(typeof v==="string")return pyString(v);if(typeof v==="boolean")return v?"true":"false";if(typeof v==="number")return String(v);
 if(v&&Object.keys(v).length===1&&typeof v.__number_token==="string")return v.__number_token;
 const pad=" ".repeat(n),next=" ".repeat(n+2);
 if(Array.isArray(v))return v.length?"[\n"+v.map(x=>next+pyDump(x,n+2)).join(",\n")+"\n"+pad+"]":"[]";
 const ks=Object.keys(v).sort();return ks.length?"{\n"+ks.map(k=>next+pyString(k)+": "+pyDump(v[k],n+2)).join(",\n")+"\n"+pad+"}":"{}";
}
module.exports={lossless,pyDump};
