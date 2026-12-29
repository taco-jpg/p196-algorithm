"use strict";
function parseNumbers(text){
 let i=0;const numbers=[];
 const ws=()=>{while(/\s/.test(text[i]||"")&&i<text.length)i++;};
 function val(path){ws();const c=text[i];
  if(c==='"'){const a=i++;let esc=false;while(i<text.length){const x=text[i++];if(esc){esc=false;continue;}if(x==="\\"){esc=true;continue;}if(x==='"')return JSON.parse(text.slice(a,i));}throw Error("Unclosed JSON string");}
  if(c==="{"){i++;ws();const o={};if(text[i]==="}"){i++;return o;}while(true){const k=val([]);if(typeof k!=="string"||Object.prototype.hasOwnProperty.call(o,k))throw Error("Duplicate/invalid JSON key");ws();if(text[i++]!==":")throw Error("Missing colon");o[k]=val(path.concat(k));ws();const x=text[i++];if(x==="}")break;if(x!==",")throw Error("Missing object comma");}return o;}
  if(c==="["){i++;ws();const a=[];if(text[i]==="]"){i++;return a;}while(true){a.push(val(path.concat(a.length)));ws();const x=text[i++];if(x==="]")break;if(x!==",")throw Error("Missing array comma");}return a;}
  for(const [t,v]of[["true",true],["false",false],["null",null]])if(text.slice(i,i+t.length)===t){i+=t.length;return v;}
  const m=/^-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/.exec(text.slice(i));if(!m)throw Error("Invalid JSON token at "+i);i+=m[0].length;numbers.push({path,token:m[0]});const n=Number(m[0]);if(!Number.isFinite(n))throw Error("Nonfinite JSON number");return n;
 }
 const value=val([]);ws();if(i!==text.length)throw Error("Trailing JSON data");return{value,numbers};
}
function pyDump(value,numbers){
 const num=new Map((numbers||[]).map(x=>[JSON.stringify(x.path),x.token]));
 const quote=s=>JSON.stringify(s).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 function ser(v,path,depth){
  if(v===null)return"null";if(typeof v==="string")return quote(v);if(typeof v==="boolean")return v?"true":"false";
  if(typeof v==="number")return num.get(JSON.stringify(path))??String(v);
  const pad="  ".repeat(depth),child="  ".repeat(depth+1);
  if(Array.isArray(v))return v.length?"[\n"+v.map((x,i)=>child+ser(x,path.concat(i),depth+1)).join(",\n")+"\n"+pad+"]":"[]";
  const keys=Object.keys(v).sort();return keys.length?"{\n"+keys.map(k=>child+quote(k)+": "+ser(v[k],path.concat(k),depth+1)).join(",\n")+"\n"+pad+"}":"{}";
 }return ser(value,[],0)+"\n";
}
function stageRecords(resultText){
 const parsed=parseNumbers(resultText),result=parsed.value,records=[];
 for(let i=0;i<result.stages.length;i++){
  const marked=result.stages[i],record={...marked};delete record.name;
  const numbers=parsed.numbers.filter(x=>x.path[0]==="stages"&&x.path[1]===i&&x.path[2]!=="name").map(x=>({path:x.path.slice(2),token:x.token}));
  records.push({name:marked.name,record,numbers,serialized:pyDump(record,numbers)});
 }return{records,number_count:records.reduce((n,x)=>n+x.numbers.length,0)};
}
module.exports={parseNumbers,pyDump,stageRecords};
