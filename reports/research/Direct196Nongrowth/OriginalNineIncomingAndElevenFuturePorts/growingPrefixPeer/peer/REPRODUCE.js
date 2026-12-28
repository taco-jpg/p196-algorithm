function reproduce(checkerRaw,inputRaw){const run=new Function(checkerRaw+";return review;")();return JSON.stringify(run(JSON.parse(inputRaw)),null,2)+"\n";}
