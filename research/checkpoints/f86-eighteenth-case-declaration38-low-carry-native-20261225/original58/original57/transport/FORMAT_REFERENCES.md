# Format references

- [RFC 1951](https://www.rfc-editor.org/rfc/rfc1951): DEFLATE block types and numeric tables.
- [RFC 1952](https://www.rfc-editor.org/rfc/rfc1952): gzip header and trailer structure.

The decoder is an original bounded implementation. Its emitted subset uses one member, method8 and flags0. Other optional header forms are rejected. The workflow uses Python's existing gzip module, verifies its round trip, and preserves the sealed research artifact before producing this transport.
