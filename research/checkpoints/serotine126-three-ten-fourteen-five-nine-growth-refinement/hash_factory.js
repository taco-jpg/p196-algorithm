function makeHash(digests,hashSource){const make=new Function(digests+"\nreturn makeStreamingDigests;")();return new Function("D",hashSource+"\nreturn hashText;")(make());}
