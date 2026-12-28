# ClusterFuzzLite build image (plan §7 step 6): the OSS-Fuzz Rust builder, pinned by digest in
# PINS.md, with this repository, the pinned W3C test suite for the seed corpus, and the pinned
# libxml2.
FROM gcr.io/oss-fuzz-base/base-builder-rust@sha256:541705229a909aa61d989856bd20f69229b593ab1d8cf298dddb02e1f7a8ba13
COPY . $SRC/pruvo
WORKDIR $SRC/pruvo
# Outside the repository's directory, in case the action mounts the checkout over it.
RUN scripts/fetch-xmlts.sh && mv formats/xml/oracle/xmlts $SRC/xmlts
# The pinned libxml2, built as a shared library, for the `preload` target (decision 0024).
RUN apt-get update && apt-get install -y --no-install-recommends pkg-config
RUN scripts/fetch-libxml2.sh && mv formats/xml/ffi/libxml2 $SRC/libxml2
COPY .clusterfuzzlite/build.sh $SRC/
