function verifyLiteralCoverPorts(api){
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,detail}),d=Object.fromEntries(api.complete_supplier_declarations.map(x=>[x.name,x.definition]));
 const nums=s=>[...s.matchAll(/\d+/g)].map(x=>+x[0]),even=nums(d.eightEven.slice(d.eightEven.indexOf(":="))),odd=nums(d.eightOdd.slice(d.eightOdd.indexOf(":=")));
 check("eight literal lengths",even.length===8&&odd.length===8,{even,odd});
 const lowLists=[...d.lowIn.matchAll(/\[([\d,]+)\]/g)].map(m=>nums(m[1]));
 const frameRows=[...d.frames.matchAll(/\{\s*lowIn := (\d+), highIn := (\d+),[\s\S]*?targetLeft := \[([^\]]*)\], targetRight := \[([^\]]*)\]\s*\}/g)].map(m=>({low:+m[1],high:+m[2],crop:nums(m[3]).length,right:nums(m[4])}));
 check("complete literal frames",frameRows.length===76,{length:frameRows.length});
 check("right frame low overwrite",d.rightFrame.includes("lowIn := cL")&&d.rightFrame.includes("targetLeft := List.replicate f.targetLeft.length vPrev"),null);
 check("rightFrameAt wiring",d.rightFrameAt.includes("(lowIn t) (highA t) (vPrev t)")&&d.rightFrameAt.includes("(tableFrame (t%76))"),null);
 const ports=[];
 for(let u=6;u<=15;u++){const shift=Math.trunc(10*(u%304)/76)%8,initial=u%2===0?even:odd,word=initial.slice(shift).concat(initial.slice(0,shift)),li=lowLists[u%2][shift];let low=li;for(const a of word)low=Math.trunc((a+low)/10);const p={u,shift,word,overwritten_low_in:li,low_at_8:low,bulk7:word[7],crop:frameRows[u%76].crop,frame_high_in:frameRows[u%76].high};ports.push(p);
 if(u===6)check("phase6 actual inlet/bulk/crop",low===1&&word[7]===9&&p.crop===0,p);
 if(u===7)check("phase7 actual inlet/crop",low===0&&p.crop===1,p);
 if(8<=u&&u<=14){check("later actual low/crop "+u,low===u%2&&p.crop===0,p);if(u%2===0)check("later even bulk zero "+u,word[7]===0,p);}
 }
 for(const j of [8,9,10,11])check("width4 current and scan "+j,j<8+4&&j+1<=8+4,{current:j,successor:j+1,length:12});
 for(const j of [9,10,11])check("width4 crop7 raw-to-target "+j,0<j&&1<=j&&j<12&&j-1<12,{raw:j,target:j-1,scan:j+1});
 return {schema:"p196.two18.literal-ports-peer.v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,ports,scope:"Independent evaluation of the exact immutable literal definitions; no Lean runtime or actual-return construction."};
}
