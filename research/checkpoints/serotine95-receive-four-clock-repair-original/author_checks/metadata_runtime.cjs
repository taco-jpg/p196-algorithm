"use strict";
module.exports = function(){

function canon(x){if(Array.isArray(x))return x.map(canon);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]));return x;}
function J(x){return JSON.stringify(canon(x),null,2)+"\n";}
function clone(x){return JSON.parse(JSON.stringify(x));}
function pyJSON(value){function e(v,depth,key){if(typeof v==="number"){let s=JSON.stringify(v);if((key==="elapsed_seconds"||key==="aggregate_wall_seconds")&&Number.isInteger(v))s+=".0";return s;}
if(v===null||typeof v==="boolean"||typeof v==="string")return JSON.stringify(v).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
const arr=Array.isArray(v),keys=arr?v.map((_,i)=>i):Object.keys(v).sort();if(!keys.length)return arr?"[]":"{}";const pad="  ".repeat(depth+1),end="  ".repeat(depth);return(arr?"[":"{")+"\n"+keys.map(k=>pad+(arr?"":e(k,0,"")+": ")+e(v[k],depth+1,k)).join(",\n")+"\n"+end+(arr?"]":"}");}return e(value,0,"")+"\n";}
function frame(src,before,after,count){let n=src.split(before).length-1;if(n!==count)throw Error("frame occurrence "+n+" != "+count+" for "+before.slice(0,100));return src.split(before).join(after);}
function blocks(s){const a=[...s.matchAll(/^(?:async )?(def|class) ([A-Za-z_][A-Za-z_0-9]*)[^\n]*/gm)];return Object.fromEntries(a.map((m,i)=>[m[2],s.slice(m.index,a[i+1]?.index??s.length)]));}
return {canon,J,clone,pyJSON,frame,blocks};

};
