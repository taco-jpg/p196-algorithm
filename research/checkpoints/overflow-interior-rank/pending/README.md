# Historical and pending sources

These files are outside the registered build. They carry no proof credit.

* The first InteriorParity attempt here is superseded by the checked version in [the proof directory](../P196/Direct196Overflow/InteriorParity.lean.txt). The errors are retained in the main evidence packet.
* InteriorFamily proposes a separation for every even width from 32 using the checked [BinaryEmbedding](https://github.com/taco-jpg/p196-algorithm/tree/4042e0ea190d9470201d4530478916e248465f96/research/checkpoints/direct196-overflow-binary-code) and [ActualInterior](https://github.com/taco-jpg/p196-algorithm/commit/d82c4106ab0cb7315323303b425b0a659e0bc90c). The proposed positive first hit in two steps would have no earlier positive predecessor at any width. The initial compiler run had no verdict when saved here. See the newer [checked source](../P196/Direct196Overflow/InteriorFamily.lean.txt) and [receipt](../logs/InteriorFamily-01) for the completed separation.
* InteriorTransport imports [NineCode.two_carries](https://github.com/taco-jpg/p196-algorithm/blob/edf9b55d5405e7cf7af609579167fe8d2cad3f91/research/checkpoints/nongrowing-nine-code/NineCode.lean.in) and proposes a stronger cut using nonadjacent zeros of opposite parity. The source is awaiting compilation.

The [checked checkpoint](https://github.com/taco-jpg/p196-algorithm/tree/d82c4106ab0cb7315323303b425b0a659e0bc90c/research/checkpoints/overflow-interior-rank) through ActualInterior stands unchanged. No decimal 196 resolution is claimed.
