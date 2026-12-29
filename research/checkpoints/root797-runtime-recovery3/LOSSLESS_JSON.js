function parseLosslessJSON(s){
 let i=0;const ws=()=>{while(/\s/.test(s[i]||"")&&i<s.length)i++;};
 function val(){ws();const c=s[i];if(c==='"'){const start=i++;let closed=false;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"'){closed=true;break;}}if(!closed)throw Error("JSON string");return JSON.parse(s.slice(start,i));}
 if(c==="{"){i++;const o={};ws();if(s[i]==="}"){i++;return o;}while(true){ws();if(s[i]!=='"')throw Error("JSON key");const k=val();if(Object.prototype.hasOwnProperty.call(o,k))throw Error("Duplicate JSON key");ws();if(s[i++]!==":")throw Error("JSON colon");Object.defineProperty(o,k,{value:val(),writable:true,enumerable:true,configurable:true});ws();const e=s[i++];if(e==="}")return o;if(e!==",")throw Error("JSON object");}}
 if(c==="["){i++;const a=[];ws();if(s[i]==="]"){i++;return a;}while(true){a.push(val());ws();const e=s[i++];if(e==="]")return a;if(e!==",")throw Error("JSON array");}}
 for(const[t,v]of[["true",true],["false",false],["null",null]])if(s.slice(i,i+t.length)===t){i+=t.length;return v;}
 const m=s.slice(i).match(/^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/);if(!m)throw Error("JSON value");i+=m[0].length;if(/^-?[0-9]+$/.test(m[0])&&!Number.isSafeInteger(Number(m[0])))return m[0];const n=Number(m[0]);if(!Number.isFinite(n))throw Error("Nonfinite JSON");return n;}
 const r=val();ws();if(i!==s.length)throw Error("JSON trailing data");return r;
}
