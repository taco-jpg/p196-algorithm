"use strict";
if(!Array.isArray(P)||P.length!==5)throw Error("Expected five complete input parts");
const found=new Map();
for(const p of P){if(p.schema!=="p196.retained.local-firstentry.peer-input-part.v1"||!Number.isInteger(p.part)||found.has(p.part))throw Error("Bad or duplicate part");found.set(p.part,p);}
if([...found.keys()].sort((a,b)=>a-b).join(",")!=="0,1,2,3,4")throw Error("Missing input part");
const root=found.get(0),data={...root.metadata},expected=["originals","authority","custody","evidence"];
for(let i=1;i<5;i++){const p=found.get(i);if(p.section!==expected[i-1]||Object.hasOwn(data,p.section))throw Error("Changed input section");data[p.section]=p.value;}
if(!Array.isArray(root.top_level_key_order)||new Set(root.top_level_key_order).size!==root.top_level_key_order.length||Object.keys(data).length!==root.top_level_key_order.length||root.top_level_key_order.some(k=>!Object.hasOwn(data,k)))throw Error("Incomplete top-level input");
return Object.fromEntries(root.top_level_key_order.map(k=>[k,data[k]]));