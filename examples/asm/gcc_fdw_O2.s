.text 

.global main

f:      xorl    %eax, %eax
        leaq    -1(%rdi), %rdx
        testb   $1, %dil          # teste la parité de n
        je      .L2
        movq    %rdi, %rax        # traite le cas impair
        movq    %rdx, %rdi
        testq   %rdx, %rdx        # et teste si n=1
        je      .L11
.L2:
        leaq    -1(%rax,%rdi,2), %rax   # procède de 2 en 2 en faisant
        subq    $2, %rdi                # s += n + n-1; n -= 2
        jne     .L2
        ret
.L11:
        ret

main:   pushq   %rbx
        xorq    %rax, %rax
        popq    %rbx
        ret

