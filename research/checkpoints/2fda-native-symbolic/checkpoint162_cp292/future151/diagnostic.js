const carry=(a,z)=>Math.floor((a+z)/10),low=(a,z)=>(a+z)%10;
function no(p,x=0,y=0){if(!p.length)return[[]];let out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(carry(a,z)===y&&p[0]===low(a,x)+low(a,z))for(const s of no(p.slice(1),carry(a,x),z))out.push([a,...s]);return out;}
function over(p,prev,x,y){if(!p.length)return[0,1].some(z=>carry(prev,z)===y)?[[]]:[];let out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(carry(prev,z)===y&&p[0]===low(a,x)+low(prev,z))for(const s of over(p.slice(1),a,carry(a,x),z))out.push([a,...s]);return out;}
